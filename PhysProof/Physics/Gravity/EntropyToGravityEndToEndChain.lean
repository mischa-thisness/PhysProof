import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.SpacetimePointDictionary
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative
import PhysProof.Foundations.ItFromBit.QubitOrderCausalCone
import PhysProof.Foundations.ItFromBit.TwoInteractingBallsAreQubits
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Entropy-to-Gravity Chain — Free-scalar relative entropy to vacuum plus assumed 1/4G local area balance gives GW and Newton laws; flat 4D linearized gravity, harmonic gauge, static matter step, and L01-L07 gap open. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EntropyAreaControls
open PhysProof.SpacetimePointDictionary
open PhysProof.Physics.QFT.FreeField
open PhysProof.ItFromBit
open scoped BigOperators ContDiff ComplexOrder MatrixOrder

namespace PhysProof.EntropyToGravityEndToEndChain

section Definitions

def newtonPotential (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (x : MinkowskiSpace) : ℝ :=
  -(1 / 2) * h x 0 0

def spatialLaplacian (φ : MinkowskiSpace → ℝ) (x : MinkowskiSpace) : ℝ :=
  ∑ i : Fin 3, pd i.succ (pd i.succ φ) x

def OpenStep_L07_AdmissiblePerturbation
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  LinearizedAreaIdentity.AdmissiblePerturbation h

def OpenStep_L10_CoherentAreaBalance (m : ℝ) (hm : 0 < m) (G : ℝ)
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (f : SchwartzSpace4) : Prop :=
  0 < G ∧
    ∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0

def OpenStep_L10_StressAreaBalance (G : ℝ)
    (h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 < G ∧
    ∀ (g : PoincareCover) (s : ℝ),
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
          quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0

def OpenStep_ConservedDecayingMatter
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Smooth Set.univ T ∧
    (∀ x : MinkowskiSpace, (T x)ᵀ = T x) ∧
    (∀ (x : MinkowskiSpace) (ν : Fin 4), PlanesToLinearizedEinstein.flatDiv T ν x = 0) ∧
    (∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g))) ∧
    (∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g))) ∧
    Tendsto (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0)
      atTop (𝓝 0)

def OpenStep_HarmonicGauge
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0

def OpenStep_QuasiStaticPotential
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : MinkowskiSpace, pd 0 (pd 0 (newtonPotential h)) x = 0

def OpenStep_PressurelessSource
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : MinkowskiSpace, ∑ i : Fin 3, T x i.succ i.succ = 0

def smoothedPlummerDensity (M a : ℝ) (x : MinkowskiSpace) : ℝ :=
  3 * M * a ^ 2 /
    (4 * Real.pi * (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 *
      Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def smoothedPlummerStress (M a : ℝ) (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then smoothedPlummerDensity M a x else 0

def smoothedPointMassPerturbation (G M a : ℝ) (x : MinkowskiSpace) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (2 * G * M / Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) •
    (1 : Matrix (Fin 4) (Fin 4) ℝ)

def staticQuadDiagWeight (a : Fin 4) : ℝ :=
  if a = 0 then 3 else 1

def staticQuadNonDecayPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    (if a = b then -2 * lorentzInner x x * staticQuadDiagWeight a else 0) +
      (minkowskiMat (d := 4) a a * x a) * (staticQuadDiagWeight b * x b) +
      (minkowskiMat (d := 4) b b * x b) * (staticQuadDiagWeight a * x a)

def staticGaussianPot (x : MinkowskiSpace) : ℝ :=
  Real.exp (-(x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

def staticGaussianNonHarmonicGauge (x : MinkowskiSpace) : Fin 4 → ℝ :=
  Pi.single 0 (x 0 * staticGaussianPot x)

def staticGaussianStressTraceReversed (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 0 ∨ b = 0 then 0
    else
      ((if a = b then 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 4 else 0) - 4 * x a * x b) *
        staticGaussianPot x

def staticGaussianStressPerturbation (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  traceReversed staticGaussianStressTraceReversed x

def nonconservedPressurelessEightPiG (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r2 := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  LinearizedAreaIdentity.linRicciMatrix staticGaussianStressPerturbation x -
    ((1 / 6 : ℝ) * (16 * r2 ^ 2 - 80 * r2 + 60) * staticGaussianPot x) • minkowskiMat (d := 4)

def boost23SL2C : SL2C :=
  ⟨!![(2 : ℂ), Complex.I; 0, (1 / 2 : ℂ)], by
    rw [Matrix.det_fin_two]
    norm_num⟩

def boostedVacuumGW : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
  LinearizedAreaIdentity.pullbackPerturbation ((0 : MinkowskiSpace), boost23SL2C)
    LinearizedEinsteinExistence.localizedVacuumGW

end Definitions

section PrivateHelpers

private theorem admissible_of_existence
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedEinsteinExistence.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation h :=
  ⟨hh.smooth, hh.symm, hh.plane_deriv_decay, hh.ricci_null_hyperplane_integrable⟩

private theorem integrable_inv_one_add_norm_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private theorem linRicci_plane_integrable_of_admissible
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (g : PoincareCover) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (PlanesToLinearizedEinstein.linRicciMatrix h
          (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) := by
  obtain ⟨C, hC⟩ := hh.plane_deriv_decay g 0
  let C₁ : ℝ := max C 0
  let k : MinkowskiSpace := PlanesToLinearizedEinstein.poincareNullDir g
  have haff : Continuous (fun y : Fin 2 → ℝ =>
      PlanesToLinearizedEinstein.poincareEdgeParam g 0 y) := by
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam 0 y) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
    exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
      continuous_const
  have hric_cont : Continuous (PlanesToLinearizedEinstein.linRicciMatrix h) := by
    refine continuous_pi fun b => continuous_pi fun d => ?_
    exact continuousOn_univ.mp
      (PlanesToLinearizedEinstein.smooth_linRicciMatrix isOpen_univ hh.smooth b d).continuousOn
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      quad (PlanesToLinearizedEinstein.linRicciMatrix h
          (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y)) k k) := by
    have hfun : (fun y : Fin 2 → ℝ =>
        quad (PlanesToLinearizedEinstein.linRicciMatrix h
            (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y)) k k) =
        fun y => ∑ a : Fin 4, ∑ b : Fin 4,
          k a * (PlanesToLinearizedEinstein.linRicciMatrix h
            (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y) a b * k b) := by
      funext y
      simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hfun]
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact continuous_const.mul
      ((((continuous_apply b).comp ((continuous_apply a).comp (hric_cont.comp haff)))).mul
        continuous_const)
  have hmink (a : Fin 4) : |minkowskiMat (d := 4) a a| = 1 := by
    fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
  refine (integrable_inv_one_add_norm_cube_fin2.const_mul (128 * ‖k‖ ^ 2 * C₁)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  let x := PlanesToLinearizedEinstein.poincareEdgeParam g 0 y
  have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
  have hpd2 : ∀ a b c d : Fin 4, |pd c (pd d (fun z => h z a b)) x| ≤ C₁ / (1 + ‖y‖) ^ 3 :=
    fun a b c d => (hC y a b c d).2.trans (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
  have hric_bd : ∀ b d : Fin 4, |linRicci h b d x| ≤ 8 * (C₁ / (1 + ‖y‖) ^ 3) := fun b d => by
    unfold linRicci
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin 4, |linRiemann h a b a d x|
        ≤ ∑ _a : Fin 4, 2 * (C₁ / (1 + ‖y‖) ^ 3) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [linRiemann_formula isOpen_univ hh.smooth (mem_univ x) a b a d,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hmink a, mul_one]
          have t1 := abs_add_le
            (pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x -
              pd d (pd b (fun z => h z a a)) x)
            (pd d (pd a (fun z => h z a b)) x)
          have t2 := abs_sub
            (pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x)
            (pd d (pd b (fun z => h z a a)) x)
          have t3 := abs_sub
            (pd a (pd b (fun z => h z d a)) x)
            (pd a (pd a (fun z => h z d b)) x)
          have hb1 := hpd2 d a a b
          have hb2 := hpd2 d b a a
          have hb3 := hpd2 a a d b
          have hb4 := hpd2 a b d a
          linarith
      _ = 8 * (C₁ / (1 + ‖y‖) ^ 3) := by simp; ring
  have hk_bd (a : Fin 4) : |k a| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm k a
  rw [Real.norm_eq_abs]
  have hq_exp : quad (PlanesToLinearizedEinstein.linRicciMatrix h x) k k =
      ∑ a : Fin 4, ∑ b : Fin 4, k a * (linRicci h a b x * k b) := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum,
      PlanesToLinearizedEinstein.linRicciMatrix, Matrix.of_apply]
  rw [hq_exp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin 4, |∑ b : Fin 4, k a * (linRicci h a b x * k b)|
      ≤ ∑ a : Fin 4, ∑ b : Fin 4, |k a * (linRicci h a b x * k b)| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ‖k‖ * (8 * (C₁ / (1 + ‖y‖) ^ 3) * ‖k‖) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hk_bd a)
          (mul_le_mul (hric_bd a b) (hk_bd b) (abs_nonneg _) (by positivity))
          (by positivity) (norm_nonneg k)
    _ = 128 * ‖k‖ ^ 2 * C₁ * (1 / (1 + ‖y‖) ^ 3) := by simp; ring

private theorem tendsto_linEinstein_of_admissible
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) :
    Tendsto
      (fun n : ℕ => linEinstein h 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hh.plane_deriv_decay 1 0
  have hpoinc1 : ∀ y : Fin 2 → ℝ,
      LinearizedAreaIdentity.poincareEdgeParam 1 0 y =
        PlanesToLinearizedEinstein.stdEdgeParam 0 y := fun y => by
    change lorentzAction (sl2c_to_lorentz 1) (LinearizedAreaIdentity.stdEdgeParam 0 y) + 0 =
      PlanesToLinearizedEinstein.stdEdgeParam 0 y
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val,
      LinearizedAreaIdentity.stdEdgeParam, PlanesToLinearizedEinstein.stdEdgeParam]
  exact PlanesToLinearizedEinstein.tendsto_linEinstein_of_second_deriv_decay hh.smooth
    (C := C) fun y a b c d => by simpa only [hpoinc1 y] using (hC y a b c d).2

private theorem quad_linRicci_eq_c_mul_quad_of_linEinstein
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ}
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = c * T x a b)
    (g : PoincareCover) (x : MinkowskiSpace) :
    quad (LinearizedAreaIdentity.linRicciMatrix h x)
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) =
      c * quad (T x)
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) := by
  let k := LinearizedAreaIdentity.poincareNullDir g
  have hnull : lorentzInner k k = 0 :=
    (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1
  have hquad_η : quad (minkowskiMat (d := 4)) k k = 0 := by
    rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
    exact hnull
  have hmat1 : LinearizedAreaIdentity.linEinsteinMatrix h x =
      LinearizedAreaIdentity.linRicciMatrix h x -
        (linScalarCurvature h x / 2) • minkowskiMat (d := 4) := by
    ext a b
    simp [LinearizedAreaIdentity.linEinsteinMatrix, LinearizedAreaIdentity.linRicciMatrix,
      linEinstein]
  have hmat2 : LinearizedAreaIdentity.linEinsteinMatrix h x = c • T x := by
    ext a b
    exact hEin x a b
  have hq1 : quad (LinearizedAreaIdentity.linEinsteinMatrix h x) k k =
      quad (LinearizedAreaIdentity.linRicciMatrix h x) k k := by
    rw [hmat1]
    simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    rw [← quad, ← quad, hquad_η, mul_zero, sub_zero]
  have hq2 : quad (LinearizedAreaIdentity.linEinsteinMatrix h x) k k = c * quad (T x) k k := by
    rw [hmat2]
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private theorem stress_balance_iff_linearized_einstein
    {G : ℝ} (hG : 0 < G) {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T) :
    OpenStep_L10_StressAreaBalance G h T ↔
      (∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 8 * Real.pi * G * T x a b) := by
  have hdecay : ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (seq n) 0 0) atTop (𝓝 0) :=
    ⟨fun n => PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0],
      tendsto_linEinstein_of_admissible hh, hT.2.2.2.2.2⟩
  have hEq := PlanesToLinearizedEinstein.linearized_einstein_iff_poincare_edge_integral_eq
    hh.smooth hh.symm hT.1 hT.2.1 hT.2.2.1 (8 * Real.pi * G)
    hh.ricci_null_hyperplane_integrable hT.2.2.2.1
    (linRicci_plane_integrable_of_admissible hh) hT.2.2.2.2.1 hdecay
  have h4G : (4 * G : ℝ) ≠ 0 := by positivity
  have hstep1 : OpenStep_L10_StressAreaBalance G h T ↔
      (∀ (g : PoincareCover) (s : ℝ),
        ∫ y : Fin 2 → ℝ,
          quad (PlanesToLinearizedEinstein.linRicciMatrix h
              (PlanesToLinearizedEinstein.poincareEdgeParam g s y))
            (PlanesToLinearizedEinstein.poincareNullDir g)
            (PlanesToLinearizedEinstein.poincareNullDir g) =
          (8 * Real.pi * G) *
            ∫ y : Fin 2 → ℝ,
              quad (T (PlanesToLinearizedEinstein.poincareEdgeParam g s y))
                (PlanesToLinearizedEinstein.poincareNullDir g)
                (PlanesToLinearizedEinstein.poincareNullDir g)) := by
    unfold OpenStep_L10_StressAreaBalance
    rw [and_iff_right hG]
    refine forall₂_congr fun g s => ?_
    have hA := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh g s
    change (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0 ↔
      ∫ y : Fin 2 → ℝ,
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) =
        (8 * Real.pi * G) * ∫ y : Fin 2 → ℝ,
          quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)
    rw [hA]
    constructor
    · intro h0
      have h1 : LinearizedAreaIdentity.areaAccel h g s / (4 * G) =
          -(2 * Real.pi * ∫ y : Fin 2 → ℝ,
            quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g)) := by
        linarith
      have h2 := congrArg (fun u => -(4 * G) * u) h1
      field_simp [h4G] at h2
      linarith
    · intro h1
      have h2 : LinearizedAreaIdentity.areaAccel h g s =
          -(8 * Real.pi * G * ∫ y : Fin 2 → ℝ,
            quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g)) := by
        linarith
      rw [h2]
      field_simp [h4G]
      ring
  have hstep2 :
      (∀ x : MinkowskiSpace,
        PlanesToLinearizedEinstein.linEinsteinMatrix h x = (8 * Real.pi * G) • T x) ↔
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x = 8 * Real.pi * G * T x a b) := by
    constructor
    · intro hE x a b
      have hx := congrFun (congrFun (hE x) a) b
      simpa [PlanesToLinearizedEinstein.linEinsteinMatrix] using hx
    · intro hE x
      ext a b
      simpa [PlanesToLinearizedEinstein.linEinsteinMatrix] using hE x a b
  exact hstep1.trans (hEq.symm.trans hstep2)

private theorem flatDalembertian_eq_spatialLaplacian_sub_pd00
    (φ : MinkowskiSpace → ℝ) (x : MinkowskiSpace) :
    flatDalembertian φ x = spatialLaplacian φ x - pd 0 (pd 0 φ) x := by
  unfold flatDalembertian spatialLaplacian
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, ↓reduceIte, Fin.reduceEq]
  ring

private theorem newtonPotential_eq_neg_quarter_trace_traceReversed
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (x : MinkowskiSpace) :
    newtonPotential h x = -(1 / 4) * ∑ a : Fin 4, traceReversed h x a a := by
  unfold newtonPotential traceReversed metricTraceFlat
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq]
  ring

private theorem smooth_traceReversed
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} (hsmooth : Smooth Set.univ h) :
    Smooth Set.univ (traceReversed h) := by
  have htr : ContDiffOn ℝ ∞ (metricTraceFlat h) Set.univ := by
    unfold metricTraceFlat
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => contDiffOn_const.mul (hsmooth a b)
  intro a b
  have heq : (fun x => traceReversed h x a b) =
      fun x => h x a b - (1 / 2 * metricTraceFlat h x) * minkowskiMat (d := 4) a b := by
    ext x
    simp [traceReversed]
  rw [heq]
  exact (hsmooth a b).sub ((contDiffOn_const.mul htr).mul contDiffOn_const)

private theorem flatDalembertian_const_mul_sum_fin4
    (c : ℝ) (F : Fin 4 → MinkowskiSpace → ℝ)
    (hF : ∀ a : Fin 4, ContDiffOn ℝ ∞ (F a) Set.univ) (x : MinkowskiSpace) :
    flatDalembertian (fun z => c * ∑ a : Fin 4, F a z) x =
      c * ∑ a : Fin 4, flatDalembertian (F a) x := by
  have hpd2 : ∀ μ : Fin 4,
      pd μ (pd μ (fun z => c * ∑ a : Fin 4, F a z)) x =
        c * ∑ a : Fin 4, pd μ (pd μ (F a)) x := by
    intro μ
    have h1 : pd μ (fun z => c * ∑ a : Fin 4, F a z) =
        fun z => c * ∑ a : Fin 4, pd μ (F a) z := by
      ext z
      have hdiff : ∀ a : Fin 4, DifferentiableAt ℝ (F a) z := fun a =>
        differentiableAt_of_smoothOn isOpen_univ (hF a) (mem_univ z)
      rw [pd_const_mul c (DifferentiableAt.fun_sum fun a _ => hdiff a) μ,
        pd_sum Finset.univ (fun a _ => hdiff a) μ]
    have hdiff2 : ∀ a : Fin 4, DifferentiableAt ℝ (pd μ (F a)) x := fun a =>
      differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hF a) μ) (mem_univ x)
    rw [h1, pd_const_mul c (DifferentiableAt.fun_sum fun a _ => hdiff2 a) μ,
      pd_sum Finset.univ (fun a _ => hdiff2 a) μ]
  unfold flatDalembertian
  simp only [hpd2]
  rw [Finset.mul_sum]
  calc ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * (c * ∑ a : Fin 4, pd μ (pd μ (F a)) x)
      = ∑ μ : Fin 4, ∑ a : Fin 4, c * (minkowskiMat (d := 4) μ μ * pd μ (pd μ (F a)) x) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin 4, ∑ μ : Fin 4, c * (minkowskiMat (d := 4) μ μ * pd μ (pd μ (F a)) x) :=
        Finset.sum_comm
    _ = ∑ a : Fin 4, c * ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (pd μ (F a)) x := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]

end PrivateHelpers

section ChainLinks

theorem link1_vacuum_coherent_entropy_to_stress_balance
    {m : ℝ} (hm : 0 < m) (G : ℝ)
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (f : SchwartzSpace4) :
    OpenStep_ConservedDecayingMatter
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤) ∧
    (OpenStep_L10_CoherentAreaBalance m hm G h f ↔
      OpenStep_L10_StressAreaBalance G h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)) := by
  let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
  let h₀ := LinearizedEinsteinExistence.gravitySolution m hm 1 f
  have hadm₀ : LinearizedAreaIdentity.AdmissiblePerturbation h₀ :=
    admissible_of_existence (LinearizedEinsteinExistence.gravitySolution_admissible m hm 1 f)
  have hEin₀ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₀ a b x = (8 * Real.pi) * T x a b := fun x a b => by
    have h1 : linEinstein h₀ a b x = 8 * Real.pi * 1 * T x a b :=
      LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm 1 f x a b
    linarith
  have h8pi_ne : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hT_smooth : Smooth Set.univ T :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f
  have hT_symm : ∀ x, (T x)ᵀ = T x :=
    NullRayEntropyDerivative.canonicalScalarStressEnergy_symm (2 * Real.pi * m)
      (ClassicalWaveModularEnergy.classicalWave m hm f)
  have hT_cons : ∀ (x : MinkowskiSpace) (ν : Fin 4),
      PlanesToLinearizedEinstein.flatDiv T ν x = 0 := fun x ν => by
    rw [PlanesToLinearizedEinstein.flatDiv_eq_minkowski_divergence
      isOpen_univ hT_smooth (mem_univ x) ν]
    exact ClassicalWaveModularEnergy.classicalWaveStressEnergy_conserved m hm f x ν
  have hT_null_eq : ∀ (g : PoincareCover) (x : MinkowskiSpace),
      quad (T x) (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) =
        (1 / (8 * Real.pi)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h₀ x)
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := fun g x => by
    rw [quad_linRicci_eq_c_mul_quad_of_linEinstein hEin₀ g x]
    field_simp [h8pi_ne]
  have hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) := fun g => by
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => (1 / (8 * Real.pi)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h₀
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) :=
      funext fun z => hT_null_eq g _
    rw [hfun]
    exact (hadm₀.ricci_null_hyperplane_integrable g).const_mul _
  have hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) := fun g => by
    have hfun : (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun y => (1 / (8 * Real.pi)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h₀
              (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) :=
      funext fun y => hT_null_eq g _
    rw [hfun]
    exact (linRicci_plane_integrable_of_admissible hadm₀ g).const_mul _
  have hT_decay : Tendsto (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0)
      atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
        fun n : ℕ => (1 / (8 * Real.pi)) *
          linEinstein h₀ 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) := by
      funext n
      have h1 : linEinstein h₀ 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) =
          8 * Real.pi * T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0 :=
        hEin₀ (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0
      rw [h1]
      field_simp [h8pi_ne]
    rw [hfun]
    simpa only [mul_zero] using
      (tendsto_linEinstein_of_admissible hadm₀).const_mul (1 / (8 * Real.pi))
  refine ⟨⟨hT_smooth, hT_symm, hT_cons, hT_int, hT_plane_int, hT_decay⟩, ?_, ?_⟩
  · intro g s
    exact (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
      hm f g s).1
  · unfold OpenStep_L10_CoherentAreaBalance OpenStep_L10_StressAreaBalance
    refine and_congr Iff.rfl (forall₂_congr fun g s => ?_)
    rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.1]

theorem link2_stress_balance_to_linearized_einstein
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hbal : OpenStep_L10_StressAreaBalance G h T) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G * T x a b) 0) := by
  have hEin := (stress_balance_iff_linearized_einstein hbal.1 hh hT).mp hbal
  refine ⟨hEin, fun x a b => ?_⟩
  have hd := hasDerivAt_einsteinMatrix_perturbed isOpen_univ hh.smooth (fun y _ => hh.symm y)
    (mem_univ x) a b
  rwa [hEin x a b] at hd

theorem link2_linearized_einstein_to_stress_balance
    {G : ℝ} (hG : 0 < G) {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) :
    OpenStep_L10_StressAreaBalance G h T :=
  (stress_balance_iff_linearized_einstein hG hh hT).mpr hEin

theorem link3_linearized_einstein_to_harmonic_wave_eq
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsmooth : Smooth Set.univ h)
    (hsymm : ∀ x : MinkowskiSpace, (h x)ᵀ = h x)
    (hgauge : OpenStep_HarmonicGauge h)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) ∧
    (∀ x : MinkowskiSpace, T x = 0 → ∀ a b : Fin 4,
      flatDalembertian (fun z => traceReversed h z a b) x = 0) := by
  have hwave : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b := by
    intro x a b
    have hpd0 : ∀ c μ : Fin 4, pd c (lorenzDiv h μ) x = 0 := fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ x) c, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hsmooth (fun y _ => hsymm y)
      (mem_univ x) a b
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlin
    linarith [hEin x a b]
  refine ⟨hwave, fun x hTx a b => ?_⟩
  rw [hwave x a b, hTx, Matrix.zero_apply, mul_zero]

theorem link4_harmonic_wave_eq_to_newton_poisson
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsmooth : Smooth Set.univ h)
    (hwave : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) :
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x - pd 0 (pd 0 (newtonPotential h)) x =
        4 * Real.pi * G * (T x 0 0 + ∑ i : Fin 3, T x i.succ i.succ)) ∧
    (OpenStep_QuasiStaticPotential h → OpenStep_PressurelessSource T →
      ∀ x : MinkowskiSpace,
        spatialLaplacian (newtonPotential h) x = 4 * Real.pi * G * T x 0 0) := by
  have htr_sm := smooth_traceReversed hsmooth
  have hrel : ∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x - pd 0 (pd 0 (newtonPotential h)) x =
        4 * Real.pi * G * (T x 0 0 + ∑ i : Fin 3, T x i.succ i.succ) := by
    intro x
    rw [← flatDalembertian_eq_spatialLaplacian_sub_pd00]
    have hfun : newtonPotential h = fun z => -(1 / 4) * ∑ a : Fin 4, traceReversed h z a a :=
      funext (newtonPotential_eq_neg_quarter_trace_traceReversed h)
    rw [hfun, flatDalembertian_const_mul_sum_fin4 (-(1 / 4))
      (fun a z => traceReversed h z a a) (fun a => htr_sm a a) x]
    simp only [hwave]
    rw [Fin.sum_univ_succ]
    simp only [← Finset.mul_sum]
    ring
  refine ⟨hrel, fun hstat hpres x => ?_⟩
  have hx := hrel x
  rw [hstat x, hpres x, sub_zero, add_zero] at hx
  exact hx

end ChainLinks

section EndToEndChainTheorems

theorem coherent_balance_end_to_end_chain
    {m G : ℝ} (hm : 0 < m)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} (f : SchwartzSpace4)
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hbal : OpenStep_L10_CoherentAreaBalance m hm G h f)
    (hgauge : OpenStep_HarmonicGauge h) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) 0) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x =
        -(16 * Real.pi * G) *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
    (∀ x : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x = 0 →
      ∀ a b : Fin 4, flatDalembertian (fun z => traceReversed h z a b) x = 0) ∧
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x - pd 0 (pd 0 (newtonPotential h)) x =
        4 * Real.pi * G *
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 +
            ∑ i : Fin 3,
              ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x i.succ i.succ)) := by
  obtain ⟨hT, _, hiff⟩ := link1_vacuum_coherent_entropy_to_stress_balance hm G h f
  obtain ⟨hEin, hFirst⟩ := link2_stress_balance_to_linearized_einstein hh hT (hiff.mp hbal)
  obtain ⟨hWave, hVac⟩ :=
    link3_linearized_einstein_to_harmonic_wave_eq hh.smooth hh.symm hgauge hEin
  obtain ⟨hNewt, _⟩ := link4_harmonic_wave_eq_to_newton_poisson hh.smooth hWave
  exact ⟨hEin, hFirst, hWave, hVac, hNewt⟩

theorem static_coherent_wave_vanishes
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4)
    (hstat : ∀ x : MinkowskiSpace, pd 0 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0) :
    (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x = 0) ∧
    (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x = 0) := by
  have hderiv_zero : ∀ x : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWave m hm (PauliJordan.coordinateDeriv 0 f) x = 0 := by
    intro x
    rw [← ClassicalWaveModularEnergy.pd_classicalWave m hm 0 f x]
    exact hstat x
  have hrest_deriv_zero : massShellRestrictionFn m hm (PauliJordan.coordinateDeriv 0 f) = 0 := by
    by_contra hne
    obtain ⟨⟨x, hx⟩, _, _, _⟩ :=
      LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero
        m hm 1 one_pos (PauliJordan.coordinateDeriv 0 f) hne
    exact hx (hderiv_zero x)
  have hrest_zero : massShellRestrictionFn m hm f = 0 := by
    funext p
    have hp := congrFun hrest_deriv_zero p
    rw [PauliJordan.restriction_coordinateDeriv m hm 0 f p] at hp
    change -(2 * (Real.pi : ℂ) * Complex.I) * (onShellEnergy m hm p : ℂ) *
      massShellRestrictionFn m hm f p = 0 at hp
    have hc1 : -(2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hc2 : (onShellEnergy m hm p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (onShellEnergy_pos m hm p).ne'
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hc1 hc2)
  have hwave0 : ∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x = 0 := by
    intro x
    unfold ClassicalWaveModularEnergy.classicalWave ClassicalWaveModularEnergy.classicalWaveFourier
    rw [hrest_zero]
    simp
  refine ⟨hwave0, fun x => ?_⟩
  have hfun : ClassicalWaveModularEnergy.classicalWave m hm f = fun _ => 0 := funext hwave0
  ext a b
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
    ClassicalWaveModularEnergy.classicalMassPotential
  rw [hfun]
  simp [pd_const]

theorem weak_static_source_end_to_end_chain
    {G : ℝ} {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : OpenStep_L07_AdmissiblePerturbation h)
    (hT : OpenStep_ConservedDecayingMatter T)
    (hbal : OpenStep_L10_StressAreaBalance G h T)
    (hgauge : OpenStep_HarmonicGauge h)
    (hstat : OpenStep_QuasiStaticPotential h)
    (hpres : OpenStep_PressurelessSource T) :
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = -(16 * Real.pi * G) * T x a b) ∧
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x = 4 * Real.pi * G * T x 0 0) := by
  obtain ⟨hEin, _⟩ := link2_stress_balance_to_linearized_einstein hh hT hbal
  obtain ⟨hWave, _⟩ := link3_linearized_einstein_to_harmonic_wave_eq hh.smooth hh.symm hgauge hEin
  obtain ⟨_, hPois⟩ := link4_harmonic_wave_eq_to_newton_poisson hh.smooth hWave
  exact ⟨hEin, hWave, hPois hstat hpres⟩

theorem end_to_end_chain_combined_witness
    {m G M a : ℝ} (hm : 0 < m) (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) :
    (∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      OpenStep_HarmonicGauge h ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, flatDalembertian (fun z => traceReversed h z 0 0) x < 0)) ∧
    (OpenStep_L07_AdmissiblePerturbation LinearizedEinsteinExistence.localizedVacuumGW ∧
      OpenStep_L10_CoherentAreaBalance m hm G LinearizedEinsteinExistence.localizedVacuumGW 0 ∧
      OpenStep_HarmonicGauge LinearizedEinsteinExistence.localizedVacuumGW ∧
      (∀ (x : MinkowskiSpace) (a' b' : Fin 4),
        flatDalembertian (fun z =>
          traceReversed LinearizedEinsteinExistence.localizedVacuumGW z a' b') x = 0) ∧
      linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0) ∧
    (OpenStep_L07_AdmissiblePerturbation (smoothedPointMassPerturbation G M a) ∧
      OpenStep_ConservedDecayingMatter (smoothedPlummerStress M a) ∧
      OpenStep_L10_StressAreaBalance G
        (smoothedPointMassPerturbation G M a) (smoothedPlummerStress M a) ∧
      OpenStep_HarmonicGauge (smoothedPointMassPerturbation G M a) ∧
      OpenStep_QuasiStaticPotential (smoothedPointMassPerturbation G M a) ∧
      OpenStep_PressurelessSource (smoothedPlummerStress M a) ∧
      (∀ x : MinkowskiSpace,
        0 < smoothedPlummerDensity M a x ∧
        spatialLaplacian (newtonPotential (smoothedPointMassPerturbation G M a)) x =
          4 * Real.pi * G * smoothedPlummerDensity M a x) ∧
      (∫ r in Set.Ioi (0 : ℝ),
        4 * Real.pi * r ^ 2 * smoothedPlummerDensity M a ![0, r, 0, 0] = M) ∧
      (∀ (x : MinkowskiSpace) (r : ℝ), 0 < r → r ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 →
        Tendsto (fun ε => newtonPotential (smoothedPointMassPerturbation G M ε) x)
          (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M) / r)) ∧
        ∀ i : Fin 3,
          Tendsto (fun ε => -(pd i.succ (newtonPotential (smoothedPointMassPerturbation G M ε)) x))
            (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M * x i.succ / r ^ 3))))) := by
  sorry

end EndToEndChainTheorems

section PerHypothesisNecessityCounterexamples

theorem necessity_admissible_perturbation_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := staticQuadNonDecayPerturbation
    ¬ OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    (∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      deriv (deriv (fun τ : ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s = 0) ∧
    OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    linEinstein h 0 0 0 ≠
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 0 0 0 ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_all_wedges_in_balance_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := 0
    ∃ f : SchwartzSpace4,
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_HarmonicGauge h ∧
      (∀ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareShiftedWedge g b →
        ∀ s < b,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
      (∀ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareOppositeWedge g b →
        ∀ s > b,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareShiftedWedge g b) ∧
      (∃ (g : PoincareCover) (b : ℝ),
        Function.support (f : PauliJordan.Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' EntropyAreaControls.poincareOppositeWedge g b) ∧
      ¬ OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      (∃ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x ≠
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  sorry

theorem necessity_area_balance_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := LinearizedAreaIdentity.smoothedNewtonianPerturbation
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    ¬ OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    ¬ OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    linEinstein h 0 0 0 ≠
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 0 0 0 ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_area_balance_nonzero_wave_counterexample
    {m G c : ℝ} (hm : 0 < m) (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      OpenStep_L07_AdmissiblePerturbation h ∧
      ¬ OpenStep_L10_CoherentAreaBalance m hm G h f ∧
      OpenStep_HarmonicGauge h ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∃ x : MinkowskiSpace,
        linEinstein h 0 0 x ≠
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 ∧
        flatDalembertian (fun z => traceReversed h z 0 0) x ≠
          -(16 * Real.pi * G) *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) := by
  sorry

theorem necessity_harmonic_gauge_counterexample
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h := LinearizedAreaIdentity.pureGauge staticGaussianNonHarmonicGauge
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    OpenStep_L10_CoherentAreaBalance m hm G h 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    ¬ OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0) ∧
    flatDalembertian (fun z => traceReversed h z 0 0) 0 ≠ 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 0 := by
  sorry

theorem necessity_conserved_matter_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := staticGaussianStressPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • nonconservedPressurelessEightPiG x
    OpenStep_L07_AdmissiblePerturbation h ∧
    ¬ OpenStep_ConservedDecayingMatter T ∧
    (∃ (x : MinkowskiSpace) (ν : Fin 4), PlanesToLinearizedEinstein.flatDiv T ν x ≠ 0) ∧
    OpenStep_L10_StressAreaBalance G h T ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource T ∧
    linEinstein h 0 0 0 ≠ 8 * Real.pi * G * T 0 0 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 4 * Real.pi * G * T 0 0 0 := by
  sorry

theorem necessity_quasistatic_potential_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := boostedVacuumGW
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter 0 ∧
    OpenStep_L10_StressAreaBalance G h 0 ∧
    OpenStep_HarmonicGauge h ∧
    ¬ OpenStep_QuasiStaticPotential h ∧
    OpenStep_PressurelessSource 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = 0) ∧
    pd 0 (pd 0 (newtonPotential h)) 0 < 0 ∧
    spatialLaplacian (newtonPotential h) 0 < 0 := by
  sorry

theorem necessity_pressureless_source_counterexample
    {G : ℝ} (hG : 0 < G) :
    let h := staticGaussianStressPerturbation
    let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x => (1 / (8 * Real.pi * G)) • LinearizedAreaIdentity.linEinsteinMatrix h x
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_ConservedDecayingMatter T ∧
    OpenStep_L10_StressAreaBalance G h T ∧
    OpenStep_HarmonicGauge h ∧
    OpenStep_QuasiStaticPotential h ∧
    ¬ OpenStep_PressurelessSource T ∧
    T 0 0 0 = 0 ∧
    spatialLaplacian (newtonPotential h) 0 ≠ 4 * Real.pi * G * T 0 0 0 := by
  sorry

end PerHypothesisNecessityCounterexamples

section HarmonicSolutionAreaDivergence

theorem gravitySolution_not_convergentArea_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
    ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedEinsteinExistence.gravitySolution m hm G f) := by
  sorry

end HarmonicSolutionAreaDivergence

section HonestL01ToL07Gap

theorem l01_to_l03_meets_dictionary_and_scale_gap :
    (twoQubitPair.TurnsFirst ∧ twoQubitPair.TurnsSecond ∧ twoQubitPair.Interacts ∧
      closure (Set.range twoQubitPair.table) = twoQubitTables ∧
      closure (Set.range partialTransposedQubitPair.table) = partialTransposeTables ∧
      twoQubitTables ≠ partialTransposeTables) ∧
    (∀ x y : MinkowskiSpace,
      (ItFromBit.pauliMatrix y - ItFromBit.pauliMatrix x).PosSemidef ↔
        SpacetimePointDictionary.coordinatesCausal x y) ∧
    (∀ (lam : ℝ) (a : MinkowskiSpace), 0 < lam →
      let Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ :=
        fun X => lam • X + ItFromBit.pauliHermitian a
      Function.Bijective Φ ∧
      (∀ X Y : HermitianMat (Fin 2) ℂ, X ≤ Y ↔ Φ X ≤ Φ Y) ∧
      (a ≠ 0 → Φ 0 ≠ 0) ∧
      (∀ x : MinkowskiSpace, lorentzInner (lam • x) (lam • x) = lam ^ 2 * lorentzInner x x)) ∧
    lorentzInner ((2 : ℝ) • (![1, 0, 0, 0] : MinkowskiSpace))
        ((2 : ℝ) • (![1, 0, 0, 0] : MinkowskiSpace)) ≠
      lorentzInner (![1, 0, 0, 0] : MinkowskiSpace) ![1, 0, 0, 0] ∧
    (∀ (k : ℕ) (x y : Fin (k + 1) → ℝ),
      (∀ st : (ball k).states, ballWeight k x st ≤ ballWeight k y st) ↔
        Pregeometry.AlexandrovZeeman.CausalPrecedes x y) := by
  obtain ⟨h1, h2, h3, _, hcl1, _⟩ := twoQubitPair_witness
  obtain ⟨_, _, _, _, hcl2, _⟩ := partialTransposedQubitPair_witness
  refine ⟨⟨h1, h2, h3, hcl1, hcl2, twoQubitTables_ne_partialTransposeTables⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [ItFromBit.pauliMatrix_sub_posSemidef_iff_minkowskiPrecedes,
      SpacetimePointDictionary.coordinatesCausal_iff_minkowskiPrecedes]
    rfl
  · intro lam a hlam
    dsimp only
    let Φ : HermitianMat (Fin 2) ℂ → HermitianMat (Fin 2) ℂ :=
      fun X => lam • X + ItFromBit.pauliHermitian a
    have hord : Function.Bijective Φ ∧ ∀ X Y : HermitianMat (Fin 2) ℂ, X ≤ Y ↔ Φ X ≤ Φ Y := by
      rw [ItFromBit.hermitian_order_bijection_iff_lorentz_affine Φ]
      refine ⟨lam, hlam, LinearEquiv.refl ℝ (Fin 4 → ℝ),
        ⟨fun _ _ => rfl, by simp⟩, ItFromBit.pauliHermitian a, fun X => ?_⟩
      simp [Φ]
    refine ⟨hord.1, hord.2, ?_, ?_⟩
    · intro ha h0
      apply ha
      have hpa : ItFromBit.pauliHermitian a = 0 := by
        simpa [Φ] using h0
      exact ItFromBit.pauliHermitian.map_eq_zero_iff.mp hpa
    · intro x
      rw [lorentzInner_apply, lorentzInner_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · rw [lorentzInner_apply, lorentzInner_apply]
    norm_num
  · intro k x y
    exact ItFromBit.ballWeight_le_iff_causalPrecedes k x y

theorem l07_mass_and_coupling_underdetermined_by_causal_cone
    {m₁ m₂ G₁ G₂ : ℝ} (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hG₁ : 0 < G₁) (hG₂ : 0 < G₂)
    (hGne : G₁ ≠ G₂) :
    let hm₂ : 0 < m₂ := lt_trans hm₁ hm₁₂
    (∃ f : SchwartzSpace4,
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m₁ hm₁ f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x 0 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₁ hm₁ f g s) ∧
      (∃ x : MinkowskiSpace,
        0 < linEinstein (LinearizedEinsteinExistence.gravitySolution m₁ hm₁ G₁ f) 0 0 x) ∧
      (∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m₂ hm₂ f x = 0) ∧
      (∀ x : MinkowskiSpace,
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m₂ hm₂ f x = 0) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₂ hm₂ f g s = 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedEinsteinExistence.gravitySolution m₂ hm₂ G₁ f) a b x = 0)) ∧
    (∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      OpenStep_L07_AdmissiblePerturbation h ∧
      OpenStep_L10_CoherentAreaBalance m₁ hm₁ G₁ h f ∧
      ¬ OpenStep_L10_CoherentAreaBalance m₁ hm₁ G₂ h f) := by
  sorry

end HonestL01ToL07Gap

assert_pure_kernel newtonPotential
assert_pure_kernel spatialLaplacian
assert_pure_kernel OpenStep_L07_AdmissiblePerturbation
assert_pure_kernel OpenStep_L10_CoherentAreaBalance
assert_pure_kernel OpenStep_L10_StressAreaBalance
assert_pure_kernel OpenStep_ConservedDecayingMatter
assert_pure_kernel OpenStep_HarmonicGauge
assert_pure_kernel OpenStep_QuasiStaticPotential
assert_pure_kernel OpenStep_PressurelessSource
assert_pure_kernel smoothedPlummerDensity
assert_pure_kernel smoothedPlummerStress
assert_pure_kernel smoothedPointMassPerturbation
assert_pure_kernel staticQuadDiagWeight
assert_pure_kernel staticQuadNonDecayPerturbation
assert_pure_kernel staticGaussianPot
assert_pure_kernel staticGaussianNonHarmonicGauge
assert_pure_kernel staticGaussianStressTraceReversed
assert_pure_kernel staticGaussianStressPerturbation
assert_pure_kernel nonconservedPressurelessEightPiG
assert_pure_kernel boost23SL2C
assert_pure_kernel boostedVacuumGW

end PhysProof.EntropyToGravityEndToEndChain
