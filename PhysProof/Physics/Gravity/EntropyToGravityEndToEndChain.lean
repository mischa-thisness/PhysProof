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

/-! Entropy-to-Gravity Chain — If the relative entropy of a free wave balances area/4G on all wedges, weak gravity obeys Einstein's linear equation; Newton's law starts from an assumed balance for given matter. Flat 4D; open steps named. -/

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

private theorem pd_eq_deriv_line {f : MinkowskiSpace → ℝ} {x : MinkowskiSpace}
    (hf : DifferentiableAt ℝ f x) (c : Fin 4) :
    pd c f x = deriv (fun t : ℝ => f (x + t • Pi.single c 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single c (1 : ℝ)) (Pi.single c 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ)))
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single c 1) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • Pi.single c 1)) (pd c f x) 0 := by
    simpa only [Function.comp_def, pd] using hf'.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

private theorem pd_coord (a c : Fin 4) (x : MinkowskiSpace) :
    pd c (fun z : MinkowskiSpace => z a) x = if a = c then 1 else 0 := by
  have hd : HasFDerivAt (fun z : MinkowskiSpace => z a)
      (ContinuousLinearMap.proj a : MinkowskiSpace →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj a : MinkowskiSpace →L[ℝ] ℝ).hasFDerivAt
  rw [pd, hd.fderiv]
  change (Pi.single c (1 : ℝ) : MinkowskiSpace) a = _
  rw [Pi.single_apply]

private theorem pd_coord_sq (a c : Fin 4) (x : MinkowskiSpace) :
    pd c (fun z : MinkowskiSpace => z a ^ 2) x = if a = c then 2 * x a else 0 := by
  have hfun : (fun z : MinkowskiSpace => z a ^ 2) = fun z => z a * z a := funext fun z => sq (z a)
  have hd : DifferentiableAt ℝ (fun z : MinkowskiSpace => z a) x :=
    (ContinuousLinearMap.proj a : MinkowskiSpace →L[ℝ] ℝ).differentiableAt
  rw [hfun, pd_mul hd hd, pd_coord]
  split_ifs <;> ring

private theorem pd_coord_mul (a b c : Fin 4) (x : MinkowskiSpace) :
    pd c (fun z : MinkowskiSpace => z a * z b) x =
      (if a = c then x b else 0) + (if b = c then x a else 0) := by
  have hda : DifferentiableAt ℝ (fun z : MinkowskiSpace => z a) x :=
    (ContinuousLinearMap.proj a : MinkowskiSpace →L[ℝ] ℝ).differentiableAt
  have hdb : DifferentiableAt ℝ (fun z : MinkowskiSpace => z b) x :=
    (ContinuousLinearMap.proj b : MinkowskiSpace →L[ℝ] ℝ).differentiableAt
  rw [pd_mul hda hdb, pd_coord, pd_coord]
  split_ifs <;> ring

private theorem pd_comp_smul (c : ℝ) {f : MinkowskiSpace → ℝ} {x : MinkowskiSpace}
    (hf : DifferentiableAt ℝ f (c • x)) (a : Fin 4) :
    pd a (fun z => f (c • z)) x = c * pd a f (c • x) := by
  let L : MinkowskiSpace →L[ℝ] MinkowskiSpace := c • ContinuousLinearMap.id ℝ MinkowskiSpace
  have hL : HasFDerivAt (fun z : MinkowskiSpace => c • z) L x := L.hasFDerivAt
  have hcomp := hf.hasFDerivAt.comp x hL
  change fderiv ℝ (f ∘ fun z : MinkowskiSpace => c • z) x (Pi.single a 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (c • x)) (c • Pi.single a (1 : ℝ)) = _
  rw [map_smul, smul_eq_mul, pd]

private theorem pd_pd_comp_smul (c : ℝ) {f : MinkowskiSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b : Fin 4) (x : MinkowskiSpace) :
    pd a (pd b (fun z => f (c • z))) x = c ^ 2 * pd a (pd b f) (c • x) := by
  let L : MinkowskiSpace →L[ℝ] MinkowskiSpace := c • ContinuousLinearMap.id ℝ MinkowskiSpace
  have h1 : pd b (fun z => f (c • z)) = fun z => c * pd b f (c • z) := funext fun z =>
    pd_comp_smul c (hf.differentiable (by simp) (c • z)) b
  have hpb : ContDiff ℝ ∞ (pd b f) := contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn b)
  have hd : DifferentiableAt ℝ (fun z => pd b f (c • z)) x :=
    (hpb.differentiable (by simp) (c • x)).comp x L.differentiableAt
  rw [h1, pd_const_mul c hd a, pd_comp_smul c (hpb.differentiable (by simp) (c • x)) a]
  ring

private theorem linRiemann_smul (r : ℝ) {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (a b c d : Fin 4) (x : MinkowskiSpace) :
    linRiemann (fun y => r • h y) a b c d x = r * linRiemann h a b c d x := by
  have hr : Smooth Set.univ (fun y => r • h y) := fun i j => contDiffOn_const.mul (hh i j)
  rw [linRiemann_formula isOpen_univ hr (mem_univ x),
    linRiemann_formula isOpen_univ hh (mem_univ x)]
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => (r • h y) i j)) x = r * pd u (pd v (fun y => h y i j)) x := by
    intro u v i j
    have h1 : pd v (fun y => (r • h y) i j) = fun y => r * pd v (fun z => h z i j) y := by
      ext y
      exact pd_const_mul r (hh.apply_differentiableAt isOpen_univ (mem_univ y) i j) v
    rw [h1, pd_const_mul r
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh i j) v) (mem_univ x))]
  simp only [hpd2]
  ring

private theorem linRicci_smul (r : ℝ) {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (b d : Fin 4) (x : MinkowskiSpace) :
    linRicci (fun y => r • h y) b d x = r * linRicci h b d x := by
  unfold linRicci
  simp only [linRiemann_smul r hh, Finset.mul_sum]

private theorem linEinstein_smul (r : ℝ) {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (b d : Fin 4) (x : MinkowskiSpace) :
    linEinstein (fun y => r • h y) b d x = r * linEinstein h b d x := by
  unfold linEinstein linScalarCurvature
  simp only [linRicci_smul r hh]
  have hsum : ∑ a : Fin 4, ∑ e : Fin 4, minkowskiMat (d := 4) a e * (r * linRicci h a e x) =
      r * ∑ a : Fin 4, ∑ e : Fin 4, minkowskiMat (d := 4) a e * linRicci h a e x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  ring

private theorem lorenzDiv_smul (r : ℝ) {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (d : Fin 4) (x : MinkowskiSpace) :
    lorenzDiv (fun y => r • h y) d x = r * lorenzDiv h d x := by
  have htr : ∀ y, traceReversed (fun z => r • h z) y = r • traceReversed h y := fun y => by
    ext a b
    unfold traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j * (r * h y i j) =
        r * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j * h y i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring
  have htr_sm := smooth_traceReversed hh
  unfold lorenzDiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hfun : (fun y => traceReversed (fun z => r • h z) y a d) =
      fun y => r * traceReversed h y a d := funext fun y => by
    rw [htr y, Matrix.smul_apply, smul_eq_mul]
  rw [hfun, pd_const_mul r (htr_sm.apply_differentiableAt isOpen_univ (mem_univ x) a d) ρ]
  ring

private theorem admissible_smul (r : ℝ) {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => r • h x) := by
  refine ⟨fun a b => contDiffOn_const.mul (hh.smooth a b),
    fun x => by simp [Matrix.transpose_smul, hh.symm], fun g s => ?_, fun g => ?_⟩
  · obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    refine ⟨|r| * C, fun y a b c d => ?_⟩
    have hpd1 : pd c (fun z => (r • h z) a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        r * pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b) c
    have hpd2 : pd c (pd d (fun z => (r • h z) a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        r * pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have h1 : pd d (fun z => (r • h z) a b) = fun z => r * pd d (fun w => h w a b) z := by
        ext z
        exact pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_const_mul r
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hh.smooth a b) d) (mem_univ _))]
    constructor
    · rw [hpd1, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC y a b c d).1 (abs_nonneg r)
    · rw [hpd2, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC y a b c d).2 (abs_nonneg r)
  · have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun w => r • h w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => r *
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun w => r • h w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          r • LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) := by
        ext a b; exact linRicci_smul r hh.smooth a b _
      rw [hmat]
      simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    rw [hfun]
    exact (hh.ricci_null_hyperplane_integrable g).const_mul r

private theorem admissible_dilate {c : ℝ} (hc : 0 < c)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h (c • x)) := by
  let Lc : MinkowskiSpace →L[ℝ] MinkowskiSpace := c • ContinuousLinearMap.id ℝ MinkowskiSpace
  have hsm : Smooth Set.univ (fun x => h (c • x)) := fun a b =>
    ((contDiffOn_univ.1 (hh.smooth a b)).comp Lc.contDiff).contDiffOn
  have hsc : ∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      c • LinearizedAreaIdentity.poincareEdgeParam g s y =
        LinearizedAreaIdentity.poincareEdgeParam (c • g.1, g.2) (c * s) (c • y) := by
    intro g s y
    have hstd : c • LinearizedAreaIdentity.stdEdgeParam s y =
        LinearizedAreaIdentity.stdEdgeParam (c * s) (c • y) := by
      ext i
      fin_cases i <;> simp [LinearizedAreaIdentity.stdEdgeParam]
    change c • (lorentzAction (sl2c_to_lorentz g.2)
        (LinearizedAreaIdentity.stdEdgeParam s y) + g.1) =
      lorentzAction (sl2c_to_lorentz g.2)
        (LinearizedAreaIdentity.stdEdgeParam (c * s) (c • y)) + c • g.1
    rw [smul_add, ← hstd]
    congr 1
    exact (Matrix.mulVec_smul (sl2c_to_lorentz g.2).val c _).symm
  refine ⟨hsm, fun x => hh.symm (c • x), fun g s => ?_, fun g => ?_⟩
  · let g' : PoincareCover := (c • g.1, g.2)
    obtain ⟨C, hC⟩ := hh.plane_deriv_decay g' (c * s)
    let C₁ : ℝ := max C 0
    let M : ℝ := max 1 c⁻¹
    have hM_ge1 : 1 ≤ M := le_max_left 1 c⁻¹
    have hM_geinv : c⁻¹ ≤ M := le_max_right 1 c⁻¹
    have hC₁_nn : 0 ≤ C₁ := le_max_right C 0
    refine ⟨max (c * M ^ 2) (c ^ 2 * M ^ 3) * C₁, fun y a b d e => ?_⟩
    have hcy_norm : ‖c • y‖ = c * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have h1y : 1 + ‖y‖ ≤ M * (1 + ‖c • y‖) := by
      rw [hcy_norm]
      have h1 : ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp [hc.ne']
      have h2 : ‖y‖ ≤ M * (c * ‖y‖) :=
        calc ‖y‖ = c⁻¹ * (c * ‖y‖) := h1
          _ ≤ M * (c * ‖y‖) := mul_le_mul_of_nonneg_right hM_geinv (mul_nonneg hc.le (norm_nonneg y))
      linarith
    have hpos_y : 0 < 1 + ‖y‖ := by positivity
    have hpos_cy : 0 < 1 + ‖c • y‖ := by positivity
    have hpd1 : pd d (fun z => h (c • z) a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        c * pd d (fun z => h z a b)
          (LinearizedAreaIdentity.poincareEdgeParam g' (c * s) (c • y)) := by
      rw [pd_comp_smul c (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b) d, hsc]
    have hpd2 : pd d (pd e (fun z => h (c • z) a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        c ^ 2 * pd d (pd e (fun z => h z a b))
          (LinearizedAreaIdentity.poincareEdgeParam g' (c * s) (c • y)) := by
      rw [pd_pd_comp_smul c (contDiffOn_univ.1 (hh.smooth a b)) d e, hsc]
    constructor
    · rw [hpd1, abs_mul, abs_of_pos hc]
      have hb := (hC (c • y) a b d e).1.trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      have hsq : (1 + ‖y‖) ^ 2 ≤ M ^ 2 * (1 + ‖c • y‖) ^ 2 := by
        calc (1 + ‖y‖) ^ 2 ≤ (M * (1 + ‖c • y‖)) ^ 2 := pow_le_pow_left₀ hpos_y.le h1y 2
          _ = M ^ 2 * (1 + ‖c • y‖) ^ 2 := mul_pow _ _ 2
      have hdiv : C₁ / (1 + ‖c • y‖) ^ 2 ≤ M ^ 2 * C₁ / (1 + ‖y‖) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hC₁_nn, hsq]
      calc c * |pd d (fun z => h z a b)
            (LinearizedAreaIdentity.poincareEdgeParam g' (c * s) (c • y))|
          ≤ c * (C₁ / (1 + ‖c • y‖) ^ 2) := mul_le_mul_of_nonneg_left hb hc.le
        _ ≤ c * (M ^ 2 * C₁ / (1 + ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left hdiv hc.le
        _ = (c * M ^ 2) * C₁ / (1 + ‖y‖) ^ 2 := by ring
        _ ≤ max (c * M ^ 2) (c ^ 2 * M ^ 3) * C₁ / (1 + ‖y‖) ^ 2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₁_nn) (by positivity)
    · rw [hpd2, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
      have hb := (hC (c • y) a b d e).2.trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
      have hcube : (1 + ‖y‖) ^ 3 ≤ M ^ 3 * (1 + ‖c • y‖) ^ 3 := by
        calc (1 + ‖y‖) ^ 3 ≤ (M * (1 + ‖c • y‖)) ^ 3 := pow_le_pow_left₀ hpos_y.le h1y 3
          _ = M ^ 3 * (1 + ‖c • y‖) ^ 3 := mul_pow _ _ 3
      have hdiv : C₁ / (1 + ‖c • y‖) ^ 3 ≤ M ^ 3 * C₁ / (1 + ‖y‖) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hC₁_nn, hcube]
      calc c ^ 2 * |pd d (pd e (fun z => h z a b))
            (LinearizedAreaIdentity.poincareEdgeParam g' (c * s) (c • y))|
          ≤ c ^ 2 * (C₁ / (1 + ‖c • y‖) ^ 3) := mul_le_mul_of_nonneg_left hb (sq_nonneg c)
        _ ≤ c ^ 2 * (M ^ 3 * C₁ / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left hdiv (sq_nonneg c)
        _ = (c ^ 2 * M ^ 3) * C₁ / (1 + ‖y‖) ^ 3 := by ring
        _ ≤ max (c * M ^ 2) (c ^ 2 * M ^ 3) * C₁ / (1 + ‖y‖) ^ 3 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₁_nn) (by positivity)
  · let g' : PoincareCover := (c • g.1, g.2)
    have hric_dil : ∀ (b d : Fin 4) (x : MinkowskiSpace),
        linRicci (fun z => h (c • z)) b d x = c ^ 2 * linRicci h b d (c • x) := by
      intro b d x
      unfold linRicci
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [linRiemann_formula isOpen_univ hsm (mem_univ x),
        linRiemann_formula isOpen_univ hh.smooth (mem_univ (c • x))]
      simp only [pd_pd_comp_smul c (contDiffOn_univ.1 (hh.smooth _ _))]
      ring
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun w => h (c • w))
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => c ^ 2 *
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g' (c • z).1 (c • z).2))
            (LinearizedAreaIdentity.poincareNullDir g')
            (LinearizedAreaIdentity.poincareNullDir g') := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun w => h (c • w))
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          c ^ 2 • LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g' (c • z).1 (c • z).2) := by
        ext b d
        change linRicci (fun w => h (c • w)) b d
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          c ^ 2 * linRicci h b d (LinearizedAreaIdentity.poincareEdgeParam g' (c * z.1) (c • z.2))
        rw [hric_dil, hsc g z.1 z.2]
      rw [hmat]
      change quad (c ^ 2 • _) (LinearizedAreaIdentity.poincareNullDir g')
        (LinearizedAreaIdentity.poincareNullDir g') = _
      simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    rw [hfun]
    have he : MeasurableEmbedding (fun z : ℝ × (Fin 2 → ℝ) => c • z) :=
      (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
    have hcomp : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g' (c • z).1 (c • z).2))
          (LinearizedAreaIdentity.poincareNullDir g')
          (LinearizedAreaIdentity.poincareNullDir g')) volume := by
      change Integrable ((fun w : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g' w.1 w.2))
          (LinearizedAreaIdentity.poincareNullDir g')
          (LinearizedAreaIdentity.poincareNullDir g')) ∘ fun z => c • z) volume
      rw [← he.integrable_map_iff]
      have hmap : Measure.map (fun z : ℝ × (Fin 2 → ℝ) => c • z) volume =
          (ENNReal.ofReal |(c ^ Module.finrank ℝ ℝ)⁻¹| *
            ENNReal.ofReal |(c ^ Module.finrank ℝ (Fin 2 → ℝ))⁻¹|) •
            (volume : Measure (ℝ × (Fin 2 → ℝ))) := by
        change Measure.map (Prod.map (c • ·) (c • ·)) (volume.prod volume) = _
        rw [← Measure.map_prod_map volume volume
            (measurable_const_smul c) (measurable_const_smul c),
          Measure.map_addHaar_smul volume hc.ne', Measure.map_addHaar_smul volume hc.ne',
          Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
        rfl
      rw [hmap]
      exact (hh.ricci_null_hyperplane_integrable g').smul_measure
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact hcomp.const_mul (c ^ 2)

private theorem openStep_conservedDecayingMatter_zero :
    OpenStep_ConservedDecayingMatter
      (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ => Matrix.transpose_zero, fun _ _ => ?_,
    fun g => ?_, fun g => ?_, tendsto_const_nhds⟩
  · simp [PlanesToLinearizedEinstein.flatDiv, pd_const]
  · have h0 : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad ((0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext _; simp [quad]
    rw [h0]
    exact integrable_zero _ _ _
  · have h0 : (fun y : Fin 2 → ℝ =>
        quad ((0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
            (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext _; simp [quad]
    rw [h0]
    exact integrable_zero _ _ _

private theorem openStep_pressurelessSource_zero :
    OpenStep_PressurelessSource (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) := fun _ => by
  simp

private theorem classicalWave_zero_eq_zero (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWave m hm 0 x = 0 := by
  unfold ClassicalWaveModularEnergy.classicalWave ClassicalWaveModularEnergy.classicalWaveFourier
  rw [massShellRestrictionFn_zero]
  simp

private theorem classicalWaveStressEnergy_zero_eq_zero (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x = 0 := by
  have hφ : ClassicalWaveModularEnergy.classicalWave m hm 0 = fun _ => 0 :=
    funext (classicalWave_zero_eq_zero m hm)
  ext a b
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
    ClassicalWaveModularEnergy.classicalMassPotential
  rw [hφ]
  simp [pd_const]

private theorem wedgeArakiEntropy_zero_deriv2_eq_zero (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) :
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s = 0 := by
  rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm 0 g s).2.2.2.1]
  have h0 : (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
    funext y
    rw [classicalWaveStressEnergy_zero_eq_zero]
    simp [quad]
  rw [h0, integral_zero, mul_zero]

private def plummerR2 (a : ℝ) (x : MinkowskiSpace) : ℝ :=
  a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private def plummerU (G M a : ℝ) (x : MinkowskiSpace) : ℝ :=
  2 * G * M / Real.sqrt (plummerR2 a x)

private theorem plummerR2_pos {a : ℝ} (ha : 0 < a) (x : MinkowskiSpace) :
    0 < plummerR2 a x := by
  unfold plummerR2
  nlinarith [sq_pos_of_pos ha, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem contDiff_plummerR2 (a : ℝ) : ContDiff ℝ ∞ (plummerR2 a) := by
  unfold plummerR2
  have p1 : ContDiff ℝ ∞ (fun x : MinkowskiSpace => x 1) :=
    (ContinuousLinearMap.proj (1 : Fin 4) : MinkowskiSpace →L[ℝ] ℝ).contDiff
  have p2 : ContDiff ℝ ∞ (fun x : MinkowskiSpace => x 2) :=
    (ContinuousLinearMap.proj (2 : Fin 4) : MinkowskiSpace →L[ℝ] ℝ).contDiff
  have p3 : ContDiff ℝ ∞ (fun x : MinkowskiSpace => x 3) :=
    (ContinuousLinearMap.proj (3 : Fin 4) : MinkowskiSpace →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.add (p1.pow 2)).add (p2.pow 2)).add (p3.pow 2)

private def plummerSqrtR (a : ℝ) (x : MinkowskiSpace) : ℝ :=
  Real.sqrt (plummerR2 a x)

private def plummerGradTerm (G M a : ℝ) (c : Fin 4) (x : MinkowskiSpace) : ℝ :=
  if c = 0 then 0 else -(2 * G * M) * x c / (plummerR2 a x * Real.sqrt (plummerR2 a x))

private def plummerHessTerm (G M a : ℝ) (c d : Fin 4) (x : MinkowskiSpace) : ℝ :=
  if d = 0 ∨ c = 0 then 0
  else (if c = d then -(2 * G * M) / (plummerR2 a x * Real.sqrt (plummerR2 a x)) else 0) +
    6 * G * M * x c * x d / (plummerR2 a x ^ 2 * Real.sqrt (plummerR2 a x))

private def plummerForceTerm (G M a : ℝ) (i : Fin 3) (x : MinkowskiSpace) : ℝ :=
  G * M * x i.succ /
    ((a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
      Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))

private theorem contDiff_sqrt_plummerR2 {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (plummerSqrtR a) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (Real.contDiffAt_sqrt (plummerR2_pos ha x).ne').comp x (contDiff_plummerR2 a).contDiffAt

private theorem contDiff_plummerU (G M : ℝ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (plummerU G M a) :=
  contDiff_const.div (contDiff_sqrt_plummerR2 ha) fun x =>
    (Real.sqrt_pos.2 (plummerR2_pos ha x)).ne'

private theorem hasDerivAt_plummerR2_line (a : ℝ) (c : Fin 4) (x : MinkowskiSpace) :
    HasDerivAt (fun t : ℝ => plummerR2 a (x + t • Pi.single c 1))
      (if c = 0 then 0 else 2 * x c) 0 := by
  let e : MinkowskiSpace := Pi.single c (1 : ℝ)
  have heq : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (x + t • e) i ^ 2)
      (if i = c then 2 * x i else 0) 0 := fun i => by
    by_cases h : i = c
    · subst h
      have h1 : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x i)).fun_add (hasDerivAt_id 0)
      have hfun : (fun t : ℝ => (x + t • e) i ^ 2) = fun t => (x i + t) ^ 2 := by
        ext t; simp [e]
      rw [hfun]
      simp only [↓reduceIte]
      simpa using h1.fun_pow 2
    · have hfun : (fun t : ℝ => (x + t • e) i ^ 2) = fun _ => x i ^ 2 := by
        ext t; simp [e, Pi.single_eq_of_ne h]
      rw [hfun]
      simp only [h, ↓reduceIte]
      exact hasDerivAt_const 0 (x i ^ 2)
  have hsum :=
    (((hasDerivAt_const (0 : ℝ) (a ^ 2)).fun_add (heq 1)).fun_add (heq 2)).fun_add (heq 3)
  have hderiv : ((0 + (if (1 : Fin 4) = c then 2 * x 1 else 0)) +
      (if (2 : Fin 4) = c then 2 * x 2 else 0)) +
      (if (3 : Fin 4) = c then 2 * x 3 else 0) = if c = 0 then 0 else 2 * x c := by
    fin_cases c <;> simp
  rw [hderiv] at hsum
  exact hsum

private theorem pd_plummerU (G M : ℝ) {a : ℝ} (ha : 0 < a) (c : Fin 4) (x : MinkowskiSpace) :
    pd c (plummerU G M a) x = plummerGradTerm G M a c x := by
  unfold plummerGradTerm
  rw [pd_eq_deriv_line ((contDiff_plummerU G M ha).differentiable (by simp) x) c]
  have hr := hasDerivAt_plummerR2_line a c x
  have hpos : 0 < plummerR2 a x := plummerR2_pos ha x
  have hs0 : Real.sqrt (plummerR2 a x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h0r : plummerR2 a (x + (0 : ℝ) • Pi.single c 1) = plummerR2 a x := by simp
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (plummerR2 a (x + t • Pi.single c 1)))
      ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (plummerR2 a x))) 0 := by
    have h := (Real.hasDerivAt_sqrt (by rw [h0r]; exact hpos.ne')).comp 0 hr
    rw [h0r] at h
    exact h.congr_deriv (by ring)
  have hdiv : HasDerivAt (fun t : ℝ => 2 * G * M / Real.sqrt (plummerR2 a (x + t • Pi.single c 1)))
      (-((2 * G * M) * ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (plummerR2 a x)))) /
        (Real.sqrt (plummerR2 a x)) ^ 2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (2 * G * M)).fun_div hsq (by rw [h0r]; exact hs0)
    rw [h0r] at h
    exact h.congr_deriv (by ring)
  rw [show (fun t : ℝ => plummerU G M a (x + t • Pi.single c 1)) =
      fun t => 2 * G * M / Real.sqrt (plummerR2 a (x + t • Pi.single c 1)) from rfl,
    hdiv.deriv, Real.sq_sqrt hpos.le]
  split_ifs with hc
  · simp
  · field_simp [hpos.ne', hs0]

private theorem pd_pd_plummerU (G M : ℝ) {a : ℝ} (ha : 0 < a) (c d : Fin 4)
    (x : MinkowskiSpace) :
    pd c (pd d (plummerU G M a)) x = plummerHessTerm G M a c d x := by
  unfold plummerHessTerm
  have hpd_eq : pd d (plummerU G M a) = fun z =>
      if d = 0 then 0 else -(2 * G * M) * z d / (plummerR2 a z * Real.sqrt (plummerR2 a z)) :=
    funext fun z => pd_plummerU G M ha d z
  by_cases hd0 : d = 0
  · subst hd0
    have hz : pd 0 (plummerU G M a) = fun _ => 0 := by rw [hpd_eq]; ext z; simp
    rw [hz, pd_const]
    simp
  · have hf : pd d (plummerU G M a) =
        fun z => -(2 * G * M) * z d / (plummerR2 a z * Real.sqrt (plummerR2 a z)) := by
      rw [hpd_eq]; ext z; simp [hd0]
    have hdiff : DifferentiableAt ℝ (pd d (plummerU G M a)) x :=
      differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (contDiff_plummerU G M ha).contDiffOn d) (mem_univ x)
    rw [pd_eq_deriv_line hdiff c, hf]
    let e : MinkowskiSpace := Pi.single c (1 : ℝ)
    have hpos : 0 < plummerR2 a x := plummerR2_pos ha x
    have hs0 : Real.sqrt (plummerR2 a x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h0r : plummerR2 a (x + (0 : ℝ) • e) = plummerR2 a x := by simp
    have hnum : HasDerivAt (fun t : ℝ => -(2 * G * M) * (x + t • e) d)
        (if d = c then -(2 * G * M) else 0) 0 := by
      by_cases hdc : d = c
      · subst hdc
        have hfun : (fun t : ℝ => -(2 * G * M) * (x + t • e) d) =
            fun t => -(2 * G * M) * (x d + t) := by ext t; simp [e]
        rw [hfun]
        simp only [↓reduceIte]
        have h1 : HasDerivAt (fun t : ℝ => x d + t) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (x d)).fun_add (hasDerivAt_id 0)
        simpa using h1.const_mul (-(2 * G * M))
      · have hfun : (fun t : ℝ => -(2 * G * M) * (x + t • e) d) = fun _ => -(2 * G * M) * x d := by
          ext t; simp [e, Pi.single_eq_of_ne hdc]
        rw [hfun]
        simp only [hdc, ↓reduceIte]
        exact hasDerivAt_const 0 _
    have hr := hasDerivAt_plummerR2_line a c x
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (plummerR2 a (x + t • e)))
        ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (plummerR2 a x))) 0 := by
      have h := (Real.hasDerivAt_sqrt (by rw [h0r]; exact hpos.ne')).comp 0 hr
      rw [h0r] at h
      exact h.congr_deriv (by ring)
    have hden : HasDerivAt
        (fun t : ℝ => plummerR2 a (x + t • e) * Real.sqrt (plummerR2 a (x + t • e)))
        ((if c = 0 then 0 else 2 * x c) * Real.sqrt (plummerR2 a x) +
          plummerR2 a x *
            ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (plummerR2 a x)))) 0 := by
      have h := hr.fun_mul hsq
      rw [h0r] at h
      exact h
    have hden_ne :
        plummerR2 a (x + (0 : ℝ) • e) * Real.sqrt (plummerR2 a (x + (0 : ℝ) • e)) ≠ 0 := by
      rw [h0r]; exact mul_ne_zero hpos.ne' hs0
    have hq := hnum.fun_div hden hden_ne
    rw [h0r] at hq
    rw [hq.deriv]
    by_cases hc0 : c = 0
    · subst hc0
      have hne : d ≠ 0 := hd0
      simp [hne]
    · have hsq_eq : Real.sqrt (plummerR2 a x) ^ 2 = plummerR2 a x := Real.sq_sqrt hpos.le
      simp only [hd0, hc0, or_self, ↓reduceIte]
      by_cases hcd : c = d
      · subst hcd
        simp only [↓reduceIte, zero_smul, add_zero]
        field_simp [hpos.ne', hs0]
        rw [hsq_eq]
        ring
      · have hdc : d ≠ c := Ne.symm hcd
        simp only [hcd, hdc, ↓reduceIte, zero_smul, add_zero]
        field_simp [hpos.ne', hs0]
        rw [hsq_eq]
        ring

private theorem smoothedPointMass_eq_smul_dilate (G M : ℝ) {a : ℝ} (ha : 0 < a)
    (x : MinkowskiSpace) :
    smoothedPointMassPerturbation G M a x =
      (G * M / a) • LinearizedAreaIdentity.smoothedNewtonianPerturbation (a⁻¹ • x) := by
  ext i j
  simp only [smoothedPointMassPerturbation, LinearizedAreaIdentity.smoothedNewtonianPerturbation,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply]
  have hsqrt : Real.sqrt (1 + (a⁻¹ * x 1) ^ 2 + (a⁻¹ * x 2) ^ 2 + (a⁻¹ * x 3) ^ 2) =
      Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / a := by
    have harg : 1 + (a⁻¹ * x 1) ^ 2 + (a⁻¹ * x 2) ^ 2 + (a⁻¹ * x 3) ^ 2 =
        (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / a ^ 2 := by
      field_simp [ha.ne']
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  rw [hsqrt]
  have hs_ne : Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (plummerR2_pos ha x)).ne'
  split_ifs
  · field_simp [ha.ne', hs_ne]
  · ring

private theorem smoothedPointMass_properties (G M : ℝ) {a : ℝ} (ha : 0 < a) :
    OpenStep_L07_AdmissiblePerturbation (smoothedPointMassPerturbation G M a) ∧
    OpenStep_HarmonicGauge (smoothedPointMassPerturbation G M a) ∧
    OpenStep_QuasiStaticPotential (smoothedPointMassPerturbation G M a) ∧
    (∀ (x : MinkowskiSpace) (i j : Fin 4),
      linEinstein (smoothedPointMassPerturbation G M a) i j x =
        8 * Real.pi * G * smoothedPlummerStress M a x i j) ∧
    (∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential (smoothedPointMassPerturbation G M a)) x =
        4 * Real.pi * G * smoothedPlummerDensity M a x) ∧
    (∀ (x : MinkowskiSpace) (i : Fin 3),
      pd i.succ (newtonPotential (smoothedPointMassPerturbation G M a)) x =
        plummerForceTerm G M a i x) := by
  let h := smoothedPointMassPerturbation G M a
  have hh_eq : h = fun x =>
      (G * M / a) • LinearizedAreaIdentity.smoothedNewtonianPerturbation (a⁻¹ • x) :=
    funext (smoothedPointMass_eq_smul_dilate G M ha)
  have hadm : OpenStep_L07_AdmissiblePerturbation h := by
    rw [hh_eq]
    exact admissible_smul (G * M / a)
      (admissible_dilate (inv_pos.mpr ha)
        LinearizedAreaIdentity.smoothedNewtonian_admissible_witness.1)
  have htr_rev : ∀ (x : MinkowskiSpace) (i j : Fin 4),
      traceReversed h x i j = if i = 0 ∧ j = 0 then 2 * plummerU G M a x else 0 := by
    intro x i j
    unfold traceReversed metricTraceFlat h smoothedPointMassPerturbation plummerU plummerR2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq]
    fin_cases i <;> fin_cases j <;> norm_num <;> ring
  have hgauge : OpenStep_HarmonicGauge h := by
    intro x d
    rw [lorenzDiv_eq_diag]
    simp only [htr_rev, Fin.sum_univ_four]
    fin_cases d
    · have h0 : pd 0 (fun z => 2 * plummerU G M a z) x = 0 := by
        rw [pd_const_mul 2 ((contDiff_plummerU G M ha).differentiable (by simp) x) 0,
          pd_plummerU G M ha 0 x]
        simp [plummerGradTerm]
      simp [h0, pd_const]
    · simp [pd_const]
    · simp [pd_const]
    · simp [pd_const]
  have hnewt_eq : newtonPotential h = fun z => -(1 / 2) * plummerU G M a z := by
    funext z
    simp [newtonPotential, h, smoothedPointMassPerturbation, plummerU, plummerR2]
  have hstat : OpenStep_QuasiStaticPotential h := by
    intro x
    have hpd0 : pd 0 (newtonPotential h) = fun _ => 0 := by
      funext z
      rw [hnewt_eq, pd_const_mul _ ((contDiff_plummerU G M ha).differentiable (by simp) z) 0,
        pd_plummerU G M ha 0 z]
      simp [plummerGradTerm]
    rw [hpd0, pd_const]
  have hpd_newt : ∀ (x : MinkowskiSpace) (i : Fin 3),
      pd i.succ (newtonPotential h) x = plummerForceTerm G M a i x := by
    intro x i
    unfold plummerForceTerm
    rw [hnewt_eq, pd_const_mul _ ((contDiff_plummerU G M ha).differentiable (by simp) x) i.succ,
      pd_plummerU G M ha i.succ x]
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp only [plummerGradTerm, hne, ↓reduceIte, plummerR2]
    ring
  have hlap_u : ∀ x : MinkowskiSpace,
      spatialLaplacian (plummerU G M a) x =
        -(8 * Real.pi * G * smoothedPlummerDensity M a x) := by
    intro x
    unfold spatialLaplacian smoothedPlummerDensity
    rw [Fin.sum_univ_three]
    have h1 := pd_pd_plummerU G M ha 1 1 x
    have h2 := pd_pd_plummerU G M ha 2 2 x
    have h3 := pd_pd_plummerU G M ha 3 3 x
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    rw [h1, h2, h3]
    simp only [plummerHessTerm, Fin.reduceEq, or_self, ↓reduceIte]
    have hpos := plummerR2_pos ha x
    have hs_ne : Real.sqrt (plummerR2 a x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold plummerR2 at hpos hs_ne ⊢
    field_simp [hpos.ne', hs_ne, hpi]
    ring
  have hlap_newt : ∀ x : MinkowskiSpace,
      spatialLaplacian (newtonPotential h) x = 4 * Real.pi * G * smoothedPlummerDensity M a x := by
    intro x
    have hpd2 : ∀ i : Fin 3,
        pd i.succ (pd i.succ (newtonPotential h)) x =
          -(1 / 2) * pd i.succ (pd i.succ (plummerU G M a)) x := by
      intro i
      have h1 : pd i.succ (newtonPotential h) =
          fun z => -(1 / 2) * pd i.succ (plummerU G M a) z := by
        funext z
        rw [hnewt_eq,
          pd_const_mul _ ((contDiff_plummerU G M ha).differentiable (by simp) z) i.succ]
      rw [h1, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (contDiff_plummerU G M ha).contDiffOn i.succ) (mem_univ x)) i.succ]
    unfold spatialLaplacian
    simp only [hpd2, ← Finset.mul_sum]
    change -(1 / 2) * spatialLaplacian (plummerU G M a) x = _
    rw [hlap_u x]
    ring
  have hEin : ∀ (x : MinkowskiSpace) (i j : Fin 4),
      linEinstein h i j x = 8 * Real.pi * G * smoothedPlummerStress M a x i j := by
    intro x i j
    have hpd0 : ∀ c μ : Fin 4, pd c (lorenzDiv h μ) x = 0 := fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ x) c, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hadm.smooth
      (fun y _ => hadm.symm y) (mem_univ x) i j
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlin
    rw [hlin]
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      have hfun : (fun z => traceReversed h z 0 0) = fun z => 2 * plummerU G M a z :=
        funext fun z => by simp [htr_rev]
      rw [hfun, flatDalembertian_eq_spatialLaplacian_sub_pd00]
      have hpd00 : pd 0 (pd 0 (fun z => 2 * plummerU G M a z)) x = 0 := by
        have h1 : pd 0 (fun z => 2 * plummerU G M a z) = fun _ => 0 := by
          funext z
          rw [pd_const_mul 2 ((contDiff_plummerU G M ha).differentiable (by simp) z) 0,
            pd_plummerU G M ha 0 z]
          simp [plummerGradTerm]
        rw [h1, pd_const]
      have hlap2 : spatialLaplacian (fun z => 2 * plummerU G M a z) x =
          2 * spatialLaplacian (plummerU G M a) x := by
        unfold spatialLaplacian
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : pd k.succ (fun z => 2 * plummerU G M a z) =
            fun z => 2 * pd k.succ (plummerU G M a) z := funext fun z =>
          pd_const_mul 2 ((contDiff_plummerU G M ha).differentiable (by simp) z) k.succ
        rw [h1, pd_const_mul 2 (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (contDiff_plummerU G M ha).contDiffOn k.succ) (mem_univ x)) k.succ]
      rw [hpd00, sub_zero, hlap2, hlap_u x]
      simp [smoothedPlummerStress]
    · have hfun : (fun z => traceReversed h z i j) = fun _ => 0 :=
        funext fun z => by simp [htr_rev, hij]
      have hbox0 : flatDalembertian (fun _ : MinkowskiSpace => (0 : ℝ)) x = 0 := by
        unfold flatDalembertian
        have h0 : ∀ c : Fin 4, pd c (pd c (fun _ : MinkowskiSpace => (0 : ℝ))) x = 0 := fun c => by
          have : pd c (fun _ : MinkowskiSpace => (0 : ℝ)) = fun _ => 0 :=
            funext fun _ => pd_const 0 c
          rw [this, pd_const]
        simp [h0]
      rw [hfun, hbox0, mul_zero]
      simp [smoothedPlummerStress, hij]
  exact ⟨hadm, hgauge, hstat, hEin, hlap_newt, hpd_newt⟩

private theorem smoothedPlummer_conservedDecayingMatter (M : ℝ) {a : ℝ} (ha : 0 < a) :
    OpenStep_ConservedDecayingMatter (smoothedPlummerStress M a) := by
  let T := smoothedPlummerStress M a
  let h₁ := smoothedPointMassPerturbation 1 M a
  obtain ⟨hadm₁, _, _, hEin₁, _, _⟩ := smoothedPointMass_properties 1 M ha
  have h8pi_ne : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hEin1 : ∀ (x : MinkowskiSpace) (i j : Fin 4),
      linEinstein h₁ i j x = (8 * Real.pi) * T x i j := fun x i j => by
    have h1 := hEin₁ x i j
    simpa only [mul_one] using h1
  have hρ_sm : ContDiff ℝ ∞ (smoothedPlummerDensity M a) := by
    have heq : smoothedPlummerDensity M a = fun x =>
        (3 * M * a ^ 2) / (4 * Real.pi * plummerR2 a x ^ 2 * Real.sqrt (plummerR2 a x)) := rfl
    rw [heq]
    refine contDiff_const.div
      ((contDiff_const.mul ((contDiff_plummerR2 a).pow 2)).mul (contDiff_sqrt_plummerR2 ha))
      fun x => ?_
    have hpos := plummerR2_pos ha x
    exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero 2 hpos.ne'))
      (Real.sqrt_pos.2 hpos).ne'
  have hT_sm : Smooth Set.univ T := by
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · have hfun : (fun x => T x i j) = smoothedPlummerDensity M a := by
        funext x; simp [T, smoothedPlummerStress, hij]
      rw [hfun]
      exact hρ_sm.contDiffOn
    · have hfun : (fun x => T x i j) = fun _ => 0 := by
        funext x; simp [T, smoothedPlummerStress, hij]
      rw [hfun]
      exact contDiffOn_const
  have hT_symm : ∀ x, (T x)ᵀ = T x := fun x => by
    ext i j
    simp [T, smoothedPlummerStress, and_comm]
  have hT_cons : ∀ (x : MinkowskiSpace) (ν : Fin 4),
      PlanesToLinearizedEinstein.flatDiv T ν x = 0 := by
    intro x ν
    unfold PlanesToLinearizedEinstein.flatDiv
    rw [Fin.sum_univ_four]
    by_cases hν : ν = 0
    · subst hν
      have h0 : pd 0 (fun z => T z 0 0) x = 0 := by
        have hfun : (fun z => T z 0 0) = smoothedPlummerDensity M a := by
          funext z; simp [T, smoothedPlummerStress]
        rw [hfun, pd_eq_deriv_line (hρ_sm.differentiable (by simp) x) 0]
        have hc : (fun t : ℝ => smoothedPlummerDensity M a (x + t • Pi.single 0 1)) =
            fun _ => smoothedPlummerDensity M a x := by
          funext t
          unfold smoothedPlummerDensity
          simp
        rw [hc, deriv_const]
      have h1 : (fun z => T z 1 0) = fun _ => 0 :=
        funext fun z => by simp [T, smoothedPlummerStress]
      have h2 : (fun z => T z 2 0) = fun _ => 0 :=
        funext fun z => by simp [T, smoothedPlummerStress]
      have h3 : (fun z => T z 3 0) = fun _ => 0 :=
        funext fun z => by simp [T, smoothedPlummerStress]
      simp [h0, h1, h2, h3, pd_const]
    · have hz : ∀ μ : Fin 4, (fun z => T z μ ν) = fun _ => 0 := fun μ =>
        funext fun z => by simp [T, smoothedPlummerStress, hν]
      simp [hz, pd_const]
  have hT_null_eq : ∀ (g : PoincareCover) (x : MinkowskiSpace),
      quad (T x) (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) =
        (1 / (8 * Real.pi)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h₁ x)
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := fun g x => by
    rw [quad_linRicci_eq_c_mul_quad_of_linEinstein hEin1 g x]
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
          quad (LinearizedAreaIdentity.linRicciMatrix h₁
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) :=
      funext fun z => hT_null_eq g _
    rw [hfun]
    exact (hadm₁.ricci_null_hyperplane_integrable g).const_mul _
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
          quad (LinearizedAreaIdentity.linRicciMatrix h₁
              (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) :=
      funext fun y => hT_null_eq g _
    rw [hfun]
    exact (linRicci_plane_integrable_of_admissible hadm₁ g).const_mul _
  have hT_decay : Tendsto (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0)
      atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
        fun n : ℕ => (1 / (8 * Real.pi)) *
          linEinstein h₁ 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) := by
      funext n
      have h1 : linEinstein h₁ 0 0 (PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0]) =
          8 * Real.pi * T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0 :=
        hEin1 (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0
      rw [h1]
      field_simp [h8pi_ne]
    rw [hfun]
    simpa only [mul_zero] using
      (tendsto_linEinstein_of_admissible hadm₁).const_mul (1 / (8 * Real.pi))
  exact ⟨hT_sm, hT_symm, hT_cons, hT_int, hT_plane_int, hT_decay⟩

private theorem plummer_radial_mass_integral {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ),
      4 * Real.pi * r ^ 2 * smoothedPlummerDensity M a ![0, r, 0, 0] = M := by
  let F : ℝ → ℝ := fun r => M * r ^ 3 / ((a ^ 2 + r ^ 2) * Real.sqrt (a ^ 2 + r ^ 2))
  let f : ℝ → ℝ := fun r => 4 * Real.pi * r ^ 2 * smoothedPlummerDensity M a ![0, r, 0, 0]
  have hs_pos : ∀ r : ℝ, 0 < a ^ 2 + r ^ 2 := fun r => by
    nlinarith [sq_pos_of_pos ha, sq_nonneg r]
  have hcont : Continuous F := by
    refine (continuous_const.mul (continuous_id.pow 3)).div
      ((continuous_const.add (continuous_id.pow 2)).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))))
      fun r => mul_ne_zero (hs_pos r).ne' (Real.sqrt_pos.2 (hs_pos r)).ne'
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f r) r := by
    intro r _
    have hpos := hs_pos r
    have hsr : Real.sqrt (a ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hnum : HasDerivAt (fun t : ℝ => M * t ^ 3) (3 * M * r ^ 2) r := by
      have h1 := ((hasDerivAt_id' r).pow 3).const_mul M
      exact h1.congr_deriv (by ring)
    have hpoly : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * r) r := by
      have h1 := (hasDerivAt_const r (a ^ 2)).fun_add ((hasDerivAt_id' r).pow 2)
      exact h1.congr_deriv (by ring)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2))
        (2 * r / (2 * Real.sqrt (a ^ 2 + r ^ 2))) r :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp r hpoly).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => (a ^ 2 + t ^ 2) * Real.sqrt (a ^ 2 + t ^ 2))
        (2 * r * Real.sqrt (a ^ 2 + r ^ 2) +
          (a ^ 2 + r ^ 2) * (2 * r / (2 * Real.sqrt (a ^ 2 + r ^ 2)))) r :=
      hpoly.fun_mul hsq
    have hq := hnum.fun_div hden (mul_ne_zero hpos.ne' hsr)
    refine hq.congr_deriv ?_
    have hsq_eq : Real.sqrt (a ^ 2 + r ^ 2) ^ 2 = a ^ 2 + r ^ 2 := Real.sq_sqrt hpos.le
    dsimp only [f, smoothedPlummerDensity]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpos.ne', hsr, hpi]
    rw [hsq_eq]
    ring
  have hf_nn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r := fun r _ => by
    dsimp only [f, smoothedPlummerDensity]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  have hlim : Tendsto F atTop (𝓝 M) := by
    have hinv2 : Tendsto (fun r : ℝ => a ^ 2 / r ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsq).const_mul (a ^ 2)
    have hadd : Tendsto (fun r : ℝ => a ^ 2 / r ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
      hinv2.add tendsto_const_nhds
    have hden_lim : Tendsto
        (fun r : ℝ => (a ^ 2 / r ^ 2 + 1) * Real.sqrt (a ^ 2 / r ^ 2 + 1)) atTop
        (𝓝 ((0 + 1) * Real.sqrt (0 + 1))) :=
      hadd.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hadd)
    have hq_lim : Tendsto
        (fun r : ℝ => M / ((a ^ 2 / r ^ 2 + 1) * Real.sqrt (a ^ 2 / r ^ 2 + 1))) atTop (𝓝 M) := by
      have h := (tendsto_const_nhds (x := M)).div hden_lim
        (by norm_num : (0 + 1) * Real.sqrt (0 + 1) ≠ 0)
      have hM : M / ((0 + 1) * Real.sqrt (0 + 1)) = M := by norm_num
      rw [hM] at h
      exact h
    refine hq_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [F]
    have hsr : Real.sqrt (a ^ 2 + r ^ 2) = r * Real.sqrt (a ^ 2 / r ^ 2 + 1) := by
      have h1 : a ^ 2 + r ^ 2 = r ^ 2 * (a ^ 2 / r ^ 2 + 1) := by field_simp [hr.ne']
      rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [hsr]
    have hs1 : Real.sqrt (a ^ 2 / r ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hp1 : a ^ 2 / r ^ 2 + 1 ≠ 0 := by positivity
    have hp2 : a ^ 2 + r ^ 2 ≠ 0 := (hs_pos r).ne'
    field_simp [hr.ne', hs1, hp1, hp2]
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
    hderiv hf_nn hlim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hint
  exact hint

private theorem traceReversed_traceReversed
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (x : MinkowskiSpace) :
    traceReversed (traceReversed h) x = h x := by
  ext a b
  unfold traceReversed metricTraceFlat
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq]
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

private theorem lorentz_mul_minkowski_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMat (d := 4) * Λ.valᵀ = minkowskiMat (d := 4) := by
  have h1 : Λ.valᵀ * minkowskiMat (d := 4) * Λ.val = minkowskiMat (d := 4) := by
    rw [PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric]
    exact Λ.property.1
  have hinv : (minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) * Λ.val = 1 := by
    calc (minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) * Λ.val
        = minkowskiMat (d := 4) * (Λ.valᵀ * minkowskiMat (d := 4) * Λ.val) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMat (d := 4) * minkowskiMat (d := 4) := by rw [h1]
      _ = 1 := minkowskiMat_mul_self
  have hcomm : Λ.val * (minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) = 1 := by
    have hunit : IsUnit Λ.val.det := by
      rw [Λ.property.2.1]; exact isUnit_one
    have hB : minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4) = Λ.val⁻¹ := by
      calc minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)
          = (minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) * (Λ.val * Λ.val⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        _ = ((minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) * Λ.val) * Λ.val⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Λ.val⁻¹ := by rw [hinv, Matrix.one_mul]
    rw [hB, Matrix.mul_nonsing_inv _ hunit]
  calc Λ.val * minkowskiMat (d := 4) * Λ.valᵀ
      = Λ.val * (minkowskiMat (d := 4) * Λ.valᵀ * minkowskiMat (d := 4)) *
          minkowskiMat (d := 4) := by
        simp only [Matrix.mul_assoc, minkowskiMat_mul_self, Matrix.mul_one]
    _ = 1 * minkowskiMat (d := 4) := by rw [hcomm]
    _ = minkowskiMat (d := 4) := Matrix.one_mul _

private theorem lorentz_col0_sum_pos (Λ : RestrictedLorentzGroup) :
    0 < Λ.val 0 0 + Λ.val 0 1 := by
  have h00 := congrFun (congrFun (lorentz_mul_minkowski_transpose Λ) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq] at h00
  have hpos : 0 < Λ.val 0 0 := Λ.property.2.2
  nlinarith [sq_nonneg (Λ.val 0 2), sq_nonneg (Λ.val 0 3)]

private theorem lorentz_spatial_sq_stdEdge (Λ : RestrictedLorentzGroup) (s : ℝ) (y : Fin 2 → ℝ) :
    let u := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y
    u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
  intro u
  have h : lorentzInner u u =
      lorentzInner (LinearizedAreaIdentity.stdEdgeParam s y)
        (LinearizedAreaIdentity.stdEdgeParam s y) := by
    rw [← PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner,
      ← PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner,
      PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric,
      ← quad_congr Λ.val, Λ.property.1]
  simp only [lorentzInner_apply, LinearizedAreaIdentity.stdEdgeParam,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

private theorem pow_le_exp_bound (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m * Real.exp u := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : u / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (u / ((m + 1 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (u / ((m + 1 : ℕ) : ℝ))]
  have h2 : (u / ((m + 1 : ℕ) : ℝ)) ^ m ≤ (Real.exp (u / ((m + 1 : ℕ) : ℝ))) ^ m :=
    pow_le_pow_left₀ (div_nonneg hu hm.le) h1 m
  rw [div_pow, ← Real.exp_natCast_mul] at h2
  have h3 : (m : ℝ) * (u / ((m + 1 : ℕ) : ℝ)) ≤ u := by
    rw [mul_div_assoc', div_le_iff₀ hm]
    push_cast
    nlinarith
  have h4 : Real.exp ((m : ℝ) * (u / ((m + 1 : ℕ) : ℝ))) ≤ Real.exp u := Real.exp_le_exp.mpr h3
  have h5 := h2.trans h4
  rwa [div_le_iff₀ (pow_pos hm m), mul_comm] at h5

private theorem contDiff_staticGaussianPot : ContDiff ℝ ∞ staticGaussianPot := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : MinkowskiSpace => x i) := fun i =>
    (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp ((((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 3).pow 2)).neg

private theorem staticGaussianPot_pos (x : MinkowskiSpace) : 0 < staticGaussianPot x :=
  Real.exp_pos _

private theorem pd_staticGaussianPot (c : Fin 4) (x : MinkowskiSpace) :
    pd c staticGaussianPot x = if c = 0 then 0 else -2 * x c * staticGaussianPot x := by
  have hcoord : ∀ i : Fin 4, HasFDerivAt (fun y : MinkowskiSpace => y i ^ 2)
      ((2 * x i) • (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ)) x := fun i => by
    have h1 := (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).hasFDerivAt (x := x)
    simpa [pow_two, mul_comm, mul_assoc] using h1.pow 2
  have hsum := ((hcoord 1).add (hcoord 2)).add (hcoord 3)
  have hexp := hsum.neg.exp
  rw [pd, show fderiv ℝ staticGaussianPot x = _ from hexp.fderiv]
  change staticGaussianPot x *
      (-(((2 * x 1 * (Pi.single c (1 : ℝ) : MinkowskiSpace) 1 +
        2 * x 2 * (Pi.single c (1 : ℝ) : MinkowskiSpace) 2) +
        2 * x 3 * (Pi.single c (1 : ℝ) : MinkowskiSpace) 3))) = _
  fin_cases c <;> simp <;> ring

private theorem pd_pd_staticGaussianPot (c d : Fin 4) (x : MinkowskiSpace) :
    pd c (pd d staticGaussianPot) x =
      if c = 0 ∨ d = 0 then 0
      else ((if c = d then -2 else 0) + 4 * x c * x d) * staticGaussianPot x := by
  have h1 : pd d staticGaussianPot =
      fun z => if d = 0 then 0 else -2 * z d * staticGaussianPot z :=
    funext (pd_staticGaussianPot d)
  by_cases hd0 : d = 0
  · subst hd0
    have hz : pd 0 staticGaussianPot = fun _ => 0 := by rw [h1]; ext z; simp
    rw [hz, pd_const]; simp
  · have hfun : pd d staticGaussianPot = fun z => (-2 : ℝ) * (z d * staticGaussianPot z) := by
      rw [h1]; ext z; simp [hd0]; ring
    have hdz : DifferentiableAt ℝ (fun z : MinkowskiSpace => z d) x :=
      (ContinuousLinearMap.proj d : MinkowskiSpace →L[ℝ] ℝ).differentiableAt
    have hdg : DifferentiableAt ℝ staticGaussianPot x :=
      contDiff_staticGaussianPot.differentiable (by simp) x
    rw [hfun, pd_const_mul (-2) (hdz.fun_mul hdg) c, pd_mul hdz hdg, pd_coord,
      pd_staticGaussianPot]
    by_cases hc0 : c = 0
    · subst hc0
      have hne : d ≠ 0 := hd0
      simp [hne]
    · simp only [hc0, hd0, or_self, ↓reduceIte]
      by_cases hcd : c = d
      · subst hcd; simp; ring
      · have hdc : d ≠ c := Ne.symm hcd
        simp [hcd, hdc]; ring

private theorem staticGaussian_poly_exp_half_bound (k : ℕ) (g : PoincareCover) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ) (y : Fin 2 → ℝ),
      let x := LinearizedAreaIdentity.poincareEdgeParam g s y
      (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ k * staticGaussianPot x ≤
        K * Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
  let R : ℝ := g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2
  let A : ℝ := 5 * (5 + 6 * R)
  have hR_nn : 0 ≤ R := by positivity
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let B : ℝ := (2 * A) ^ k * (((k + 1 : ℕ) : ℝ) ^ k * Real.exp (1 / 2))
  refine ⟨B, by positivity, fun s y => ?_⟩
  dsimp only
  let Λ := sl2c_to_lorentz g.2
  let u : MinkowskiSpace := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y
  let x : MinkowskiSpace := LinearizedAreaIdentity.poincareEdgeParam g s y
  let r2 : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  have hr2_nn : 0 ≤ r2 := by positivity
  have hsp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 + y 0 ^ 2 + y 1 ^ 2 :=
    lorentz_spatial_sq_stdEdge Λ s y
  have hux : ∀ i : Fin 4, u i ^ 2 ≤ 2 * x i ^ 2 + 2 * g.1 i ^ 2 := fun i => by
    have hx_eq : x i = u i + g.1 i := rfl
    rw [hx_eq]
    nlinarith [sq_nonneg (u i + 2 * g.1 i)]
  have hu0_sq : u 0 ^ 2 ≤ 2 * r2 + 2 * R := by
    have h1 := hux 1; have h2 := hux 2; have h3 := hux 3
    dsimp only [r2, R] at h1 h2 h3 ⊢
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (g.1 0)]
  have hx0_sq : x 0 ^ 2 ≤ 4 * r2 + 6 * R := by
    have hx0 : x 0 = u 0 + g.1 0 := rfl
    have h1 : x 0 ^ 2 ≤ 2 * u 0 ^ 2 + 2 * g.1 0 ^ 2 := by
      rw [hx0]; nlinarith [sq_nonneg (u 0 - g.1 0)]
    have hg0 : g.1 0 ^ 2 ≤ R := by
      dsimp only [R]
      nlinarith [sq_nonneg (g.1 1), sq_nonneg (g.1 2), sq_nonneg (g.1 3)]
    linarith
  have hcs5 : (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 2 ≤
      5 * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    nlinarith [sq_nonneg (1 - |x 0|), sq_nonneg (1 - |x 1|), sq_nonneg (1 - |x 2|),
      sq_nonneg (1 - |x 3|), sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|),
      sq_nonneg (|x 0| - |x 3|), sq_nonneg (|x 1| - |x 2|), sq_nonneg (|x 1| - |x 3|),
      sq_nonneg (|x 2| - |x 3|), sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), sq_abs (x 3)]
  have hsum_le : 1 + |x 0| + |x 1| + |x 2| + |x 3| ≤ 2 * A * ((1 + r2) / 2) := by
    have hge1 : 1 ≤ 1 + |x 0| + |x 1| + |x 2| + |x 3| := by
      linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
    have hle_sq : 1 + |x 0| + |x 1| + |x 2| + |x 3| ≤ (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 2 := by
      nlinarith
    have h5_le : 5 * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ 2 * A * ((1 + r2) / 2) := by
      dsimp only [A, r2] at hx0_sq hr2_nn ⊢
      nlinarith
    exact hle_sq.trans (hcs5.trans h5_le)
  have hpow : (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ k ≤
      (2 * A) ^ k * (((1 + r2) / 2) ^ k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum_le k
  have hexp_b := pow_le_exp_bound k (u := (1 + r2) / 2) (by positivity)
  have hsplit : staticGaussianPot x =
      Real.exp (-(r2 / 2)) * Real.exp (-(1 / 2) * r2) := by
    change Real.exp (-r2) = _
    rw [← Real.exp_add]
    congr 1; ring
  have hcancel : Real.exp ((1 + r2) / 2) * Real.exp (-(r2 / 2)) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ k *
        (Real.exp (-(r2 / 2)) * Real.exp (-(1 / 2) * r2))
      ≤ ((2 * A) ^ k * ((1 + r2) / 2) ^ k) *
          (Real.exp (-(r2 / 2)) * Real.exp (-(1 / 2) * r2)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ ((2 * A) ^ k * (((k + 1 : ℕ) : ℝ) ^ k * Real.exp ((1 + r2) / 2))) *
          (Real.exp (-(r2 / 2)) * Real.exp (-(1 / 2) * r2)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_b (by positivity)) (by positivity)
    _ = (2 * A) ^ k * ((k + 1 : ℕ) : ℝ) ^ k *
          (Real.exp ((1 + r2) / 2) * Real.exp (-(r2 / 2))) * Real.exp (-(1 / 2) * r2) := by ring
    _ = B * Real.exp (-(1 / 2) * r2) := by rw [hcancel]; dsimp only [B]; ring

private theorem staticGaussian_poly_plane_decay (k : ℕ) (g : PoincareCover) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
      let x := LinearizedAreaIdentity.poincareEdgeParam g s y
      (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ k * staticGaussianPot x ≤ C / (1 + ‖y‖) ^ 3 := by
  obtain ⟨K, hK_nn, hK⟩ := staticGaussian_poly_exp_half_bound k g
  let Rg : ℝ := g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2
  let C : ℝ := K * Real.exp (Rg / 2) * 4096
  refine ⟨C, by positivity, fun y => ?_⟩
  dsimp only
  let Λ := sl2c_to_lorentz g.2
  let u : MinkowskiSpace := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y
  let x : MinkowskiSpace := LinearizedAreaIdentity.poincareEdgeParam g s y
  have hsp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 + y 0 ^ 2 + y 1 ^ 2 :=
    lorentz_spatial_sq_stdEdge Λ s y
  have hux : ∀ i : Fin 4, u i ^ 2 ≤ 2 * x i ^ 2 + 2 * g.1 i ^ 2 := fun i => by
    have hx_eq : x i = u i + g.1 i := rfl
    rw [hx_eq]
    nlinarith [sq_nonneg (u i + 2 * g.1 i)]
  have hy_norm : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
    have h0 : |y 0| ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (y 1)]
    have h1 : |y 1| ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (y 0)]
    have hle : ‖y‖ ≤ max |y 0| |y 1| := by
      rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
      intro i; fin_cases i <;> simp [Real.norm_eq_abs]
    have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 := by nlinarith [norm_nonneg y]
    rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hsq <;> linarith
  have hr2_lb : ‖y‖ ^ 2 / 2 - Rg ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have h1 := hux 1; have h2 := hux 2; have h3 := hux 3
    dsimp only [Rg]
    nlinarith [sq_nonneg (u 0)]
  have hexp_le : Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) ≤
      Real.exp (Rg / 2) * Real.exp (-(‖y‖ ^ 2 / 4)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpoly_exp : (1 + ‖y‖) ^ 3 ≤ 4096 * Real.exp (‖y‖ ^ 2 / 4) := by
    have hq : 1 + ‖y‖ ^ 2 / 8 ≤ Real.exp (‖y‖ ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (‖y‖ ^ 2 / 8)]
    have hsq : (1 + ‖y‖ ^ 2 / 8) ^ 2 ≤ Real.exp (‖y‖ ^ 2 / 4) := by
      calc (1 + ‖y‖ ^ 2 / 8) ^ 2 ≤ (Real.exp (‖y‖ ^ 2 / 8)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq 2
        _ = Real.exp (‖y‖ ^ 2 / 4) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have halg : (1 + ‖y‖) ^ 3 ≤ 4096 * (1 + ‖y‖ ^ 2 / 8) ^ 2 := by
      nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg (‖y‖ ^ 2 - 8), sq_nonneg ‖y‖, norm_nonneg y]
    linarith
  have hden : 0 < (1 + ‖y‖) ^ 3 := by positivity
  rw [le_div_iff₀ hden]
  calc (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ k * staticGaussianPot x * (1 + ‖y‖) ^ 3
      ≤ (K * (Real.exp (Rg / 2) * Real.exp (-(‖y‖ ^ 2 / 4)))) *
          (4096 * Real.exp (‖y‖ ^ 2 / 4)) :=
        mul_le_mul ((hK s y).trans (mul_le_mul_of_nonneg_left hexp_le hK_nn))
          hpoly_exp hden.le (by positivity)
    _ = C * (Real.exp (-(‖y‖ ^ 2 / 4)) * Real.exp (‖y‖ ^ 2 / 4)) := by dsimp only [C]; ring
    _ = C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private theorem staticGaussian_exp_half_hyperplane_integrable (g : PoincareCover) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      let x := LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2
      Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) volume := by
  let Λ := sl2c_to_lorentz g.2
  let α : ℝ := Λ.val 0 0 + Λ.val 0 1
  have hα : 0 < α := lorentz_col0_sum_pos Λ
  let L : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun z => (α * z.1 + Λ.val 0 2 * z.2 0 + Λ.val 0 3 * z.2 1, z.2)
      invFun := fun z => ((z.1 - Λ.val 0 2 * z.2 0 - Λ.val 0 3 * z.2 1) / α, z.2)
      map_add' := fun u v =>
        Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring) rfl
      map_smul' := fun r v =>
        Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring) rfl
      left_inv := fun z => Prod.ext (by field_simp [hα.ne']; ring) rfl
      right_inv := fun z => Prod.ext (by field_simp [hα.ne']; ring) rfl }
  let Lc : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × (Fin 2 → ℝ)) := L.toContinuousLinearEquiv
  let C_L : ℝ := max 1 ‖(Lc.symm : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × (Fin 2 → ℝ)))‖
  have hCL_pos : 0 < C_L := by positivity
  have hnorm_L : ∀ z : ℝ × (Fin 2 → ℝ), ‖z‖ ≤ C_L * ‖Lc z‖ := fun z => by
    have h1 := ContinuousLinearMap.le_opNorm
      (Lc.symm : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × (Fin 2 → ℝ))) (Lc z)
    change ‖Lc.symm (Lc z)‖ ≤ _ at h1
    rw [Lc.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let Rg : ℝ := g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2
  let β : ℝ := 1 / (12 * C_L ^ 2)
  have hβ : 0 < β := by positivity
  have hdom : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      Real.exp (Rg / 2) * (Real.exp (-β * z.1 ^ 2) * ∏ i : Fin 2, Real.exp (-β * z.2 i ^ 2)))
      volume :=
    ((integrable_exp_neg_mul_sq hβ).mul_prod
      (Integrable.fin_nat_prod fun _ => integrable_exp_neg_mul_sq hβ)).const_mul
      (Real.exp (Rg / 2))
  have hcont : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
      let x := LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2
      Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) := by
    have hstd : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
        LinearizedAreaIdentity.stdEdgeParam z.1 z.2) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst
        · exact (continuous_apply 0).comp continuous_snd
        · exact (continuous_apply 1).comp continuous_snd
    have hp : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
        LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) :=
      ((Matrix.mulVecLin Λ.val).toContinuousLinearMap.continuous.comp hstd).add continuous_const
    have hc : ∀ i : Fin 4, Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
        LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2 i) := fun i =>
      (continuous_apply i).comp hp
    exact Real.continuous_exp.comp
      (continuous_const.mul ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let u : MinkowskiSpace := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam z.1 z.2
  let x : MinkowskiSpace := LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2
  have hu0 : u 0 = (Lc z).1 := by
    change (Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam z.1 z.2) 0 =
      α * z.1 + Λ.val 0 2 * z.2 0 + Λ.val 0 3 * z.2 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      LinearizedAreaIdentity.stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, α]
    ring
  have hsp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = (Lc z).1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 := by
    rw [← hu0]; exact lorentz_spatial_sq_stdEdge Λ z.1 z.2
  have hLz_sq : ‖Lc z‖ ^ 2 ≤ (Lc z).1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 := by
    have hy0 : |z.2 0| ^ 2 ≤ z.2 0 ^ 2 + z.2 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z.2 1)]
    have hy1 : |z.2 1| ^ 2 ≤ z.2 0 ^ 2 + z.2 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z.2 0)]
    have hy_sq : ‖z.2‖ ^ 2 ≤ z.2 0 ^ 2 + z.2 1 ^ 2 := by
      have hle : ‖z.2‖ ≤ max |z.2 0| |z.2 1| := by
        rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
        intro i; fin_cases i <;> simp [Real.norm_eq_abs]
      have hsq : ‖z.2‖ ^ 2 ≤ (max |z.2 0| |z.2 1|) ^ 2 := by nlinarith [norm_nonneg z.2]
      rcases max_cases |z.2 0| |z.2 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hsq <;> linarith
    have hmax : ‖Lc z‖ = max |(Lc z).1| ‖z.2‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]; rfl
    rw [hmax]
    rcases max_cases |(Lc z).1| ‖z.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · rw [sq_abs]; linarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
    · linarith [sq_nonneg (Lc z).1]
  have hz_sum : z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 ≤ 3 * ‖z‖ ^ 2 := by
    have h1 : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
    have h2a : |z.2 0| ≤ ‖z.2‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z.2 0
    have h2 : |z.2 0| ≤ ‖z‖ := h2a.trans (norm_snd_le z)
    have h3a : |z.2 1| ≤ ‖z.2‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z.2 1
    have h3 : |z.2 1| ≤ ‖z‖ := h3a.trans (norm_snd_le z)
    have s1 : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs z.1]; nlinarith [abs_nonneg z.1, norm_nonneg z]
    have s2 : z.2 0 ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs (z.2 0)]; nlinarith [abs_nonneg (z.2 0), norm_nonneg z]
    have s3 : z.2 1 ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← sq_abs (z.2 1)]; nlinarith [abs_nonneg (z.2 1), norm_nonneg z]
    linarith
  have hz_le_u : z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 ≤ 3 * C_L ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    have h1 : ‖z‖ ^ 2 ≤ C_L ^ 2 * ‖Lc z‖ ^ 2 := by
      have := hnorm_L z
      nlinarith [norm_nonneg z, norm_nonneg (Lc z)]
    nlinarith [sq_nonneg C_L]
  have hux : ∀ i : Fin 4, u i ^ 2 ≤ 2 * x i ^ 2 + 2 * g.1 i ^ 2 := fun i => by
    have hx_eq : x i = u i + g.1 i := rfl
    rw [hx_eq]; nlinarith [sq_nonneg (u i + 2 * g.1 i)]
  have hx_lb : β * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2) - Rg / 2 ≤
      (1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    have h1 := hux 1; have h2 := hux 2; have h3 := hux 3
    have hβeq : β * (3 * C_L ^ 2) = 1 / 4 := by
      dsimp only [β]; field_simp [hCL_pos.ne']; ring
    have h4 : β * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2) ≤ (1 / 4) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      calc β * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2)
          ≤ β * (3 * C_L ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) :=
            mul_le_mul_of_nonneg_left hz_le_u hβ.le
        _ = (β * (3 * C_L ^ 2)) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
        _ = (1 / 4) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by rw [hβeq]
    dsimp only [Rg]
    linarith
  have hexp_eq : Real.exp (Rg / 2) *
      (Real.exp (-β * z.1 ^ 2) * ∏ i : Fin 2, Real.exp (-β * z.2 i ^ 2)) =
      Real.exp (Rg / 2 - β * (z.1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2)) := by
    simp only [Fin.prod_univ_two, ← Real.exp_add]
    congr 1; ring
  rw [hexp_eq]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem staticGaussianStress_properties :
    OpenStep_L07_AdmissiblePerturbation staticGaussianStressPerturbation ∧
    OpenStep_HarmonicGauge staticGaussianStressPerturbation ∧
    OpenStep_QuasiStaticPotential staticGaussianStressPerturbation ∧
    (∀ x : MinkowskiSpace, linEinstein staticGaussianStressPerturbation 0 0 x = 0) ∧
    (∀ x : MinkowskiSpace,
      ∑ i : Fin 3, linEinstein staticGaussianStressPerturbation i.succ i.succ x =
        -((16 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 -
            80 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + 60) * staticGaussianPot x)) ∧
    (∀ x : MinkowskiSpace,
      linScalarCurvature staticGaussianStressPerturbation x =
        (16 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 -
          80 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + 60) * staticGaussianPot x) ∧
    spatialLaplacian (newtonPotential staticGaussianStressPerturbation) 0 = -30 := by
  let h := staticGaussianStressPerturbation
  let bh := staticGaussianStressTraceReversed
  have hp_sm : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : MinkowskiSpace => x i) := fun i =>
    (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
  have hr2_sm : ContDiff ℝ ∞ (fun x : MinkowskiSpace => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :=
    (((hp_sm 1).pow 2).add ((hp_sm 2).pow 2)).add ((hp_sm 3).pow 2)
  have hbh_sm : Smooth Set.univ bh := by
    intro a b
    by_cases h0 : a = 0 ∨ b = 0
    · have hfun : (fun x => bh x a b) = fun _ => 0 := funext fun x => by
        simp [bh, staticGaussianStressTraceReversed, h0]
      rw [hfun]; exact contDiffOn_const
    · have hfun : (fun x => bh x a b) = fun x =>
          ((if a = b then 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 4 else 0) - 4 * x a * x b) *
            staticGaussianPot x := funext fun x => by
        simp [bh, staticGaussianStressTraceReversed, h0]
      rw [hfun]
      have hd : ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
          if a = b then 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 4 else 0) := by
        split_ifs
        · exact (contDiff_const.mul hr2_sm).sub contDiff_const
        · exact contDiff_const
      exact ((hd.sub ((contDiff_const.mul (hp_sm a)).mul (hp_sm b))).mul
        contDiff_staticGaussianPot).contDiffOn
  have hh_sm : Smooth Set.univ h := smooth_traceReversed hbh_sm
  have hh_symm : ∀ x, (h x)ᵀ = h x := by
    intro x
    have hbh_symm : (bh x)ᵀ = bh x := by
      ext a b
      simp only [Matrix.transpose_apply, bh, staticGaussianStressTraceReversed, Matrix.of_apply]
      by_cases h0 : b = 0 ∨ a = 0
      · have h0' : a = 0 ∨ b = 0 := h0.symm
        simp [h0, h0']
      · have h0' : ¬ (a = 0 ∨ b = 0) := fun h' => h0 h'.symm
        simp only [h0, h0', ↓reduceIte]
        by_cases hab : b = a
        · subst hab; ring
        · have hba : a ≠ b := Ne.symm hab
          simp only [hab, hba, ↓reduceIte]; ring
    ext a b
    simp only [Matrix.transpose_apply, h, staticGaussianStressPerturbation, traceReversed,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hba : staticGaussianStressTraceReversed x b a =
        staticGaussianStressTraceReversed x a b := congrFun (congrFun hbh_symm a) b
    rw [hba]
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  have htr_h : ∀ x, traceReversed h x = bh x := fun x => traceReversed_traceReversed bh x
  have hpd_poly_gauss : ∀ (P : MinkowskiSpace → ℝ), ContDiff ℝ ∞ P →
      (∀ (c : Fin 4) (x : MinkowskiSpace),
        pd c (fun z => P z * staticGaussianPot z) x =
          (pd c P x + (if c = 0 then 0 else -2 * x c * P x)) * staticGaussianPot x) := by
    intro P hP c x
    rw [pd_mul (hP.differentiable (by simp) x) (contDiff_staticGaussianPot.differentiable (by simp) x),
      pd_staticGaussianPot]
    split_ifs <;> ring
  have hpd_r2 : ∀ (c : Fin 4) (x : MinkowskiSpace),
      pd c (fun z : MinkowskiSpace => z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) x =
        if c = 0 then 0 else 2 * x c := by
    intro c x
    have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) x
    have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) x
    have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) x
    rw [pd_add (hd1.fun_add hd2) hd3 c, pd_add hd1 hd2 c, pd_coord_sq, pd_coord_sq, pd_coord_sq]
    fin_cases c <;> simp
  have hgauge : OpenStep_HarmonicGauge h := by
    intro x d
    rw [lorenzDiv_eq_diag]
    simp only [htr_h, Fin.sum_univ_four]
    have h0 : pd 0 (fun z => bh z 0 d) x = 0 := by
      have : (fun z => bh z 0 d) = fun _ => 0 := funext fun z => by
        simp [bh, staticGaussianStressTraceReversed]
      rw [this, pd_const]
    by_cases hd0 : d = 0
    · subst hd0
      have hz : ∀ a : Fin 4, (fun z => bh z a 0) = fun _ => 0 := fun a =>
        funext fun z => by simp [bh, staticGaussianStressTraceReversed]
      simp [hz, pd_const]
    · have hpd_bh : ∀ (a : Fin 4), a ≠ 0 →
          pd a (fun z => bh z a d) x =
            ((if a = d then 8 * x a else 0) - 4 * ((if a = a then x d else 0) +
                (if d = a then x a else 0)) -
              2 * x a * ((if a = d then 4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 4 else 0) -
                4 * x a * x d)) * staticGaussianPot x := by
        intro a ha0
        let P : MinkowskiSpace → ℝ := fun z =>
          (if a = d then 4 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 4 else 0) - 4 * (z a * z d)
        have hP_sm : ContDiff ℝ ∞ P := by
          have h1 : ContDiff ℝ ∞ (fun z : MinkowskiSpace =>
              if a = d then 4 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 4 else 0) := by
            split_ifs
            · exact (contDiff_const.mul hr2_sm).sub contDiff_const
            · exact contDiff_const
          exact h1.sub (contDiff_const.mul ((hp_sm a).mul (hp_sm d)))
        have hfun : (fun z => bh z a d) = fun z => P z * staticGaussianPot z := funext fun z => by
          simp only [bh, staticGaussianStressTraceReversed, Matrix.of_apply, ha0, hd0, or_self,
            ↓reduceIte, P]
          ring
        rw [hfun, hpd_poly_gauss P hP_sm a x]
        have hpdP : pd a P x =
            (if a = d then 8 * x a else 0) - 4 * ((if a = a then x d else 0) +
              (if d = a then x a else 0)) := by
          dsimp only [P]
          have hdab : DifferentiableAt ℝ (fun z : MinkowskiSpace => z a * z d) x :=
            ((hp_sm a).mul (hp_sm d)).differentiable (by simp) x
          by_cases had : a = d
          · subst had
            simp only [↓reduceIte]
            have hdr : DifferentiableAt ℝ
                (fun z : MinkowskiSpace => 4 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 4) x :=
              ((contDiff_const.mul hr2_sm).sub contDiff_const).differentiable (by simp) x
            rw [pd_sub hdr (hdab.const_mul 4) a,
              pd_sub ((hr2_sm.differentiable (by simp) x).const_mul 4) (differentiableAt_const 4) a,
              pd_const_mul 4 (hr2_sm.differentiable (by simp) x) a, pd_const, hpd_r2 a x,
              pd_const_mul 4 hdab a, pd_coord_mul]
            simp [ha0]; ring
          · have hda : d ≠ a := Ne.symm had
            simp only [had, hda, ↓reduceIte, zero_sub]
            have hneg : (fun z : MinkowskiSpace => -(4 * (z a * z d))) =
                fun z => (-4 : ℝ) * (z a * z d) := funext fun z => by ring
            rw [hneg, pd_const_mul (-4) hdab a, pd_coord_mul]
            simp only [hda, ↓reduceIte]
            ring
        rw [hpdP]
        simp only [ha0, ↓reduceIte, P]
        ring
      rw [h0, hpd_bh 1 (by decide), hpd_bh 2 (by decide), hpd_bh 3 (by decide)]
      fin_cases d
      · exact absurd rfl hd0
      · simp [minkowskiMat, minkowskiDiag]; ring
      · simp [minkowskiMat, minkowskiDiag]; ring
      · simp [minkowskiMat, minkowskiDiag]; ring
  have htr_bh : metricTraceFlat bh =
      fun x => (8 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 12) * staticGaussianPot x := by
    funext x
    rw [metricTraceFlat_eq_diag]
    simp only [Fin.sum_univ_four, bh, staticGaussianStressTraceReversed, Matrix.of_apply,
      minkowskiMat, minkowskiDiag, ↓reduceIte, Fin.reduceEq, or_self, or_true, true_or]
    ring
  have hnewt_eq : newtonPotential h =
      fun x => (3 - 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) * staticGaussianPot x := by
    funext x
    unfold newtonPotential
    have hh00 : h x 0 0 = (4 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 6) * staticGaussianPot x := by
      unfold h staticGaussianStressPerturbation traceReversed
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
        minkowskiDiag, ↓reduceIte]
      have hbh0 : staticGaussianStressTraceReversed x 0 0 = 0 := by
        simp [staticGaussianStressTraceReversed]
      have htr0 : metricTraceFlat staticGaussianStressTraceReversed x =
          (8 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - 12) * staticGaussianPot x := congrFun htr_bh x
      rw [hbh0, htr0]
      ring
    rw [hh00]; ring
  have hstat : OpenStep_QuasiStaticPotential h := by
    intro x
    have hpd0 : pd 0 (newtonPotential h) = fun _ => 0 := by
      funext z
      rw [hnewt_eq, hpd_poly_gauss (fun w => 3 - 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2))
        (contDiff_const.sub (contDiff_const.mul hr2_sm)) 0 z]
      have hpr0 : pd 0 (fun w : MinkowskiSpace => 3 - 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2)) z = 0 := by
        rw [pd_sub (differentiableAt_const 3) ((hr2_sm.differentiable (by simp) z).const_mul 2) 0,
          pd_const, pd_const_mul 2 (hr2_sm.differentiable (by simp) z) 0, hpd_r2 0 z]
        simp
      simp [hpr0]
    rw [hpd0, pd_const]
  have hlap_F : ∀ (a₀ a₁ : ℝ) (x : MinkowskiSpace),
      spatialLaplacian (fun z => (a₁ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) + a₀) *
          staticGaussianPot z) x =
        (4 * a₁ * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 +
          (4 * a₀ - 14 * a₁) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
          (6 * a₁ - 6 * a₀)) * staticGaussianPot x := by
    intro a₀ a₁ x
    let Q : MinkowskiSpace → ℝ := fun z => a₁ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) + a₀
    have hQ_sm : ContDiff ℝ ∞ Q := (contDiff_const.mul hr2_sm).add contDiff_const
    have hpd1 : ∀ i : Fin 3,
        pd i.succ (fun z => Q z * staticGaussianPot z) = fun z =>
          ((2 * a₁ - 2 * a₀) - 2 * a₁ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) * z i.succ *
            staticGaussianPot z := by
      intro i
      funext z
      rw [hpd_poly_gauss Q hQ_sm i.succ z]
      have hpdQ : pd i.succ Q z = 2 * a₁ * z i.succ := by
        dsimp only [Q]
        rw [pd_add ((hr2_sm.differentiable (by simp) z).const_mul a₁) (differentiableAt_const a₀),
          pd_const, pd_const_mul a₁ (hr2_sm.differentiable (by simp) z), hpd_r2 i.succ z]
        simp [Fin.succ_ne_zero i]; ring
      rw [hpdQ]
      simp only [Fin.succ_ne_zero i, ↓reduceIte, Q]
      ring
    have hpd2 : ∀ i : Fin 3,
        pd i.succ (pd i.succ (fun z => Q z * staticGaussianPot z)) x =
          (((2 * a₁ - 2 * a₀) - 2 * a₁ * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) +
            (-4 * a₁ - 2 * (2 * a₁ - 2 * a₀) + 4 * a₁ * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) *
              x i.succ ^ 2) * staticGaussianPot x := by
      intro i
      rw [hpd1 i]
      let R₁ : MinkowskiSpace → ℝ := fun z =>
        ((2 * a₁ - 2 * a₀) - 2 * a₁ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) * z i.succ
      have hR₁_sm : ContDiff ℝ ∞ R₁ :=
        (contDiff_const.sub (contDiff_const.mul hr2_sm)).mul (hp_sm i.succ)
      rw [hpd_poly_gauss R₁ hR₁_sm i.succ x]
      have hpdR₁ : pd i.succ R₁ x =
          -4 * a₁ * x i.succ ^ 2 +
            ((2 * a₁ - 2 * a₀) - 2 * a₁ * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
        dsimp only [R₁]
        have hdA : DifferentiableAt ℝ
            (fun z : MinkowskiSpace =>
              (2 * a₁ - 2 * a₀) - 2 * a₁ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) x :=
          (contDiff_const.sub (contDiff_const.mul hr2_sm)).differentiable (by simp) x
        have hdB : DifferentiableAt ℝ (fun z : MinkowskiSpace => z i.succ) x :=
          (hp_sm i.succ).differentiable (by simp) x
        rw [pd_mul hdA hdB i.succ, pd_coord,
          pd_sub (differentiableAt_const _) ((hr2_sm.differentiable (by simp) x).const_mul _) i.succ,
          pd_const, pd_const_mul _ (hr2_sm.differentiable (by simp) x) i.succ, hpd_r2 i.succ x]
        simp [Fin.succ_ne_zero i]; ring
      rw [hpdR₁]
      simp only [Fin.succ_ne_zero i, ↓reduceIte, R₁]
      ring
    unfold spatialLaplacian
    change ∑ i : Fin 3, pd i.succ (pd i.succ (fun z => Q z * staticGaussianPot z)) x = _
    rw [Fin.sum_univ_three, hpd2 0, hpd2 1, hpd2 2]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    ring
  have hlap_newt0 : spatialLaplacian (newtonPotential h) 0 = -30 := by
    have heq : newtonPotential h =
        fun z => ((-2) * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) + 3) * staticGaussianPot z := by
      rw [hnewt_eq]; funext z; ring
    rw [heq, hlap_F 3 (-2) 0]
    simp [staticGaussianPot]
    norm_num
  have hEin_eq_box : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = -(1 / 2) * flatDalembertian (fun z => bh z a b) x := by
    intro x a b
    have hpd0 : ∀ c μ : Fin 4, pd c (lorenzDiv h μ) x = 0 := fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ x) c, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hh_sm
      (fun y _ => hh_symm y) (mem_univ x) a b
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero, htr_h] at hlin
    exact hlin
  have hEin00 : ∀ x : MinkowskiSpace, linEinstein h 0 0 x = 0 := by
    intro x
    rw [hEin_eq_box x 0 0]
    have hz : (fun z => bh z 0 0) = fun _ => 0 := funext fun z => by
      simp [bh, staticGaussianStressTraceReversed]
    have hbox0 : flatDalembertian (fun _ : MinkowskiSpace => (0 : ℝ)) x = 0 := by
      unfold flatDalembertian
      have h0 : ∀ c : Fin 4, pd c (pd c (fun _ : MinkowskiSpace => (0 : ℝ))) x = 0 := fun c => by
        have : pd c (fun _ : MinkowskiSpace => (0 : ℝ)) = fun _ => 0 :=
          funext fun _ => pd_const 0 c
        rw [this, pd_const]
      simp [h0]
    rw [hz, hbox0, mul_zero]
  have hEin_sp_sum : ∀ x : MinkowskiSpace,
      ∑ i : Fin 3, linEinstein h i.succ i.succ x =
        -((16 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 -
            80 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + 60) * staticGaussianPot x) := by
    intro x
    simp_rw [hEin_eq_box x]
    rw [← Finset.mul_sum]
    have hsum_box : ∑ i : Fin 3, flatDalembertian (fun z => bh z i.succ i.succ) x =
        flatDalembertian (metricTraceFlat bh) x := by
      have htr_sum : metricTraceFlat bh = fun z => ∑ i : Fin 3, bh z i.succ i.succ := by
        funext z
        rw [metricTraceFlat_eq_diag, Fin.sum_univ_succ]
        have h0 : bh z 0 0 = 0 := by simp [bh, staticGaussianStressTraceReversed]
        rw [h0, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [minkowskiMat, minkowskiDiag, Fin.succ_ne_zero i]
      have hpd2 : ∀ μ : Fin 4,
          pd μ (pd μ (metricTraceFlat bh)) x =
            ∑ i : Fin 3, pd μ (pd μ (fun z => bh z i.succ i.succ)) x := by
        intro μ
        have h1 : pd μ (metricTraceFlat bh) =
            fun z => ∑ i : Fin 3, pd μ (fun w => bh w i.succ i.succ) z := by
          funext z
          rw [htr_sum, pd_sum Finset.univ fun i _ =>
            hbh_sm.apply_differentiableAt isOpen_univ (mem_univ z) i.succ i.succ]
        rw [h1, pd_sum Finset.univ fun i _ =>
          differentiableAt_of_smoothOn isOpen_univ
            (smooth_pd isOpen_univ (hbh_sm i.succ i.succ) μ) (mem_univ x)]
      unfold flatDalembertian
      simp only [hpd2, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_box, flatDalembertian_eq_spatialLaplacian_sub_pd00, htr_bh]
    have hpd00 : pd 0 (pd 0 (fun z => (8 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 12) *
        staticGaussianPot z)) x = 0 := by
      have h1 : pd 0 (fun z => (8 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 12) *
          staticGaussianPot z) = fun _ => 0 := by
        funext z
        rw [hpd_poly_gauss (fun w => 8 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) - 12)
          ((contDiff_const.mul hr2_sm).sub contDiff_const) 0 z]
        have hpr0 : pd 0 (fun w : MinkowskiSpace =>
            8 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) - 12) z = 0 := by
          rw [pd_sub ((hr2_sm.differentiable (by simp) z).const_mul 8) (differentiableAt_const 12) 0,
            pd_const, pd_const_mul 8 (hr2_sm.differentiable (by simp) z) 0, hpd_r2 0 z]
          simp
        simp [hpr0]
      rw [h1, pd_const]
    rw [hpd00, sub_zero]
    have hfun : (fun z : MinkowskiSpace =>
        (8 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - 12) * staticGaussianPot z) =
        fun z => (8 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) + (-12)) * staticGaussianPot z := by
      funext z; ring
    rw [hfun, hlap_F (-12) 8 x]
    ring
  have hR_eq : ∀ x : MinkowskiSpace,
      linScalarCurvature h x =
        (16 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 -
          80 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + 60) * staticGaussianPot x := by
    intro x
    have htrG : ∑ a : Fin 4, minkowskiMat (d := 4) a a * linEinstein h a a x =
        -linScalarCurvature h x := by
      unfold linEinstein
      have hdiag : ∀ a : Fin 4, ∑ b : Fin 4, minkowskiMat (d := 4) a b * linRicci h a b x =
          minkowskiMat (d := 4) a a * linRicci h a a x := fun a => by
        rw [Finset.sum_eq_single a]
        · intro b _ hba; rw [minkowskiMat_offdiag (Ne.symm hba), zero_mul]
        · simp
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h4 : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
          (linScalarCurvature h x / 2 * minkowskiMat (d := 4) a a) =
          2 * linScalarCurvature h x := by
        simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte,
          Fin.reduceEq]
        ring
      have hsumR : ∑ a : Fin 4, minkowskiMat (d := 4) a a * linRicci h a a x =
          linScalarCurvature h x := by
        unfold linScalarCurvature
        exact Finset.sum_congr rfl fun a _ => (hdiag a).symm
      rw [h4, hsumR]
      ring
    rw [Fin.sum_univ_succ, hEin00 x, mul_zero, zero_add] at htrG
    have hsp1 : ∑ i : Fin 3, minkowskiMat (d := 4) i.succ i.succ * linEinstein h i.succ i.succ x =
        ∑ i : Fin 3, linEinstein h i.succ i.succ x :=
      Finset.sum_congr rfl fun i _ => by simp [minkowskiMat, minkowskiDiag, Fin.succ_ne_zero i]
    rw [hsp1, hEin_sp_sum x] at htrG
    linarith
  have hpoly_pd_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : MinkowskiSpace) (a b c d : Fin 4),
      |pd c (fun z => h z a b) x| ≤
        M * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x ∧
      |pd c (pd d (fun z => h z a b)) x| ≤
        M * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
    have hterm_bd : ∀ (i j : Fin 4) (x : MinkowskiSpace) (c d : Fin 4),
        |pd c (fun z => z i * z j * staticGaussianPot z) x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x ∧
        |pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
      intro i j x c d
      let S : ℝ := 1 + |x 0| + |x 1| + |x 2| + |x 3|
      have hS1 : 1 ≤ S := by
        dsimp only [S]
        linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hxi : ∀ a : Fin 4, |x a| ≤ S := fun a => by
        dsimp only [S]
        fin_cases a <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hS2 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 1 ≤ 4)
      have hS3 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 2 ≤ 4)
      have hS3' : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 3 ≤ 4)
      have hpd1_eq : ∀ (u : Fin 4) (z : MinkowskiSpace),
          pd u (fun w => w i * w j * staticGaussianPot w) z =
            ((if i = u then z j else 0) + (if j = u then z i else 0) +
              (if u = 0 then 0 else -2 * z u * (z i * z j))) * staticGaussianPot z := fun u z => by
        rw [hpd_poly_gauss (fun w => w i * w j) ((hp_sm i).mul (hp_sm j)) u z, pd_coord_mul]
      constructor
      · rw [hpd1_eq c x, abs_mul, abs_of_pos (staticGaussianPot_pos x)]
        have hb1 : |if i = c then x j else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
        have hb2 : |if j = c then x i else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
        have hb3 : |if c = 0 then 0 else -2 * x c * (x i * x j)| ≤ 2 * S ^ 3 := by
          split_ifs
          · simp; positivity
          · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
            have h1 := hxi c; have h2 := hxi i; have h3 := hxi j
            nlinarith [abs_nonneg (x c), abs_nonneg (x i), abs_nonneg (x j),
              mul_le_mul h2 h3 (abs_nonneg _) (by positivity)]
        have htri : |(if i = c then x j else 0) + (if j = c then x i else 0) +
            (if c = 0 then 0 else -2 * x c * (x i * x j))| ≤ 64 * S ^ 4 := by
          have t1 := abs_add_le ((if i = c then x j else 0) + (if j = c then x i else 0))
            (if c = 0 then 0 else -2 * x c * (x i * x j))
          have t2 := abs_add_le (if i = c then x j else 0) (if j = c then x i else 0)
          linarith
        exact mul_le_mul_of_nonneg_right htri (staticGaussianPot_pos x).le
      · let Q : MinkowskiSpace → ℝ := fun z =>
          (if i = d then z j else 0) + (if j = d then z i else 0) +
            (if d = 0 then 0 else -2 * z d * (z i * z j))
        have hQ_sm : ContDiff ℝ ∞ Q := by
          have q1 : ContDiff ℝ ∞ (fun z : MinkowskiSpace => if i = d then z j else 0) := by
            split_ifs; exact hp_sm j; exact contDiff_const
          have q2 : ContDiff ℝ ∞ (fun z : MinkowskiSpace => if j = d then z i else 0) := by
            split_ifs; exact hp_sm i; exact contDiff_const
          have q3 : ContDiff ℝ ∞ (fun z : MinkowskiSpace =>
              if d = 0 then 0 else -2 * z d * (z i * z j)) := by
            split_ifs; exact contDiff_const
            exact (contDiff_const.mul (hp_sm d)).mul ((hp_sm i).mul (hp_sm j))
          exact (q1.add q2).add q3
        have h1 : pd d (fun w => w i * w j * staticGaussianPot w) =
            fun z => Q z * staticGaussianPot z := funext (hpd1_eq d)
        rw [h1, hpd_poly_gauss Q hQ_sm c x, abs_mul, abs_of_pos (staticGaussianPot_pos x)]
        have hQ_bd : |Q x| ≤ 4 * S ^ 3 := by
          dsimp only [Q]
          have hb1 : |if i = d then x j else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
          have hb2 : |if j = d then x i else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
          have hb3 : |if d = 0 then 0 else -2 * x d * (x i * x j)| ≤ 2 * S ^ 3 := by
            split_ifs
            · simp; positivity
            · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
              have h1 := hxi d; have h2 := hxi i; have h3 := hxi j
              nlinarith [abs_nonneg (x d), abs_nonneg (x i), abs_nonneg (x j),
                mul_le_mul h2 h3 (abs_nonneg _) (by positivity)]
          have t1 := abs_add_le ((if i = d then x j else 0) + (if j = d then x i else 0))
            (if d = 0 then 0 else -2 * x d * (x i * x j))
          have t2 := abs_add_le (if i = d then x j else 0) (if j = d then x i else 0)
          have hS13 : S ≤ S ^ 3 :=
            (pow_one S).symm.trans_le (pow_le_pow_right₀ hS1 (by decide : 1 ≤ 3))
          linarith
        have hpdQ_bd : |pd c Q x| ≤ 10 * S ^ 2 := by
          have hd1 : DifferentiableAt ℝ (fun z : MinkowskiSpace => if i = d then z j else 0) x := by
            split_ifs; exact (hp_sm j).differentiable (by simp) x; exact differentiableAt_const 0
          have hd2 : DifferentiableAt ℝ (fun z : MinkowskiSpace => if j = d then z i else 0) x := by
            split_ifs; exact (hp_sm i).differentiable (by simp) x; exact differentiableAt_const 0
          have hd3 : DifferentiableAt ℝ
              (fun z : MinkowskiSpace => if d = 0 then 0 else -2 * z d * (z i * z j)) x := by
            split_ifs
            · exact differentiableAt_const 0
            · exact (((hp_sm d).differentiable (by simp) x).const_mul (-2)).fun_mul
                (((hp_sm i).mul (hp_sm j)).differentiable (by simp) x)
          have hq1 : |pd c (fun z : MinkowskiSpace => if i = d then z j else 0) x| ≤ 1 := by
            split_ifs
            · rw [pd_coord]; split_ifs <;> norm_num
            · rw [pd_const]; norm_num
          have hq2 : |pd c (fun z : MinkowskiSpace => if j = d then z i else 0) x| ≤ 1 := by
            split_ifs
            · rw [pd_coord]; split_ifs <;> norm_num
            · rw [pd_const]; norm_num
          have hq3 : |pd c (fun z : MinkowskiSpace =>
              if d = 0 then 0 else -2 * z d * (z i * z j)) x| ≤ 6 * S ^ 2 := by
            split_ifs
            · rw [pd_const]; positivity
            · have hmul_eq : (fun z : MinkowskiSpace => -2 * z d * (z i * z j)) =
                  fun z => (-2 : ℝ) * (z d * (z i * z j)) := funext fun z => by ring
              have hdd := (hp_sm d).differentiable (by simp) x
              have hdij := ((hp_sm i).mul (hp_sm j)).differentiable (by simp) x
              rw [hmul_eq, pd_const_mul (-2) (hdd.fun_mul hdij) c, pd_mul hdd hdij,
                pd_coord, pd_coord_mul, abs_mul, abs_neg, abs_of_pos two_pos]
              have h1 := hxi d; have h2 := hxi i; have h3 := hxi j
              have ha : |(if d = c then (1 : ℝ) else 0) * (x i * x j)| ≤ S ^ 2 := by
                split_ifs
                · rw [one_mul, abs_mul, sq]; exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
                · simp; positivity
              have hb : |x d * ((if i = c then x j else 0) + (if j = c then x i else 0))| ≤
                  2 * S ^ 2 := by
                rw [abs_mul]
                have hsum : |(if i = c then x j else 0) + (if j = c then x i else 0)| ≤ 2 * S := by
                  have t := abs_add_le (if i = c then x j else 0) (if j = c then x i else 0)
                  have t1 : |if i = c then x j else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
                  have t2 : |if j = c then x i else 0| ≤ S := by split_ifs <;> simp [hxi, zero_le_one.trans hS1]
                  linarith
                calc |x d| * |(if i = c then x j else 0) + (if j = c then x i else 0)|
                    ≤ S * (2 * S) := mul_le_mul h1 hsum (abs_nonneg _) (by positivity)
                  _ = 2 * S ^ 2 := by ring
              have t := abs_add_le ((if d = c then (1 : ℝ) else 0) * (x i * x j))
                (x d * ((if i = c then x j else 0) + (if j = c then x i else 0)))
              linarith
          dsimp only [Q]
          rw [pd_add (hd1.fun_add hd2) hd3 c, pd_add hd1 hd2 c]
          have t1 := abs_add_le
            (pd c (fun z : MinkowskiSpace => if i = d then z j else 0) x +
              pd c (fun z : MinkowskiSpace => if j = d then z i else 0) x)
            (pd c (fun z : MinkowskiSpace => if d = 0 then 0 else -2 * z d * (z i * z j)) x)
          have t2 := abs_add_le
            (pd c (fun z : MinkowskiSpace => if i = d then z j else 0) x)
            (pd c (fun z : MinkowskiSpace => if j = d then z i else 0) x)
          have h1S2 : 1 ≤ S ^ 2 := by nlinarith
          linarith
        have hsec : |if c = 0 then 0 else -2 * x c * Q x| ≤ 8 * S ^ 4 := by
          split_ifs
          · simp; positivity
          · rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
            calc 2 * |x c| * |Q x| ≤ 2 * S * (4 * S ^ 3) := by
                  have h1 : 2 * |x c| ≤ 2 * S := by linarith [hxi c]
                  exact mul_le_mul h1 hQ_bd (abs_nonneg _) (by positivity)
              _ = 8 * S ^ 4 := by ring
        have htot : |pd c Q x + (if c = 0 then 0 else -2 * x c * Q x)| ≤ 64 * S ^ 4 := by
          have t := abs_add_le (pd c Q x) (if c = 0 then 0 else -2 * x c * Q x)
          linarith
        exact mul_le_mul_of_nonneg_right htot (staticGaussianPot_pos x).le
    have hconst_bd : ∀ (x : MinkowskiSpace) (c d : Fin 4),
        |pd c staticGaussianPot x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x ∧
        |pd c (pd d staticGaussianPot) x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
      intro x c d
      let S : ℝ := 1 + |x 0| + |x 1| + |x 2| + |x 3|
      have hS1 : 1 ≤ S := by
        dsimp only [S]
        linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hxi : ∀ a : Fin 4, |x a| ≤ S := fun a => by
        dsimp only [S]
        fin_cases a <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hS4 : S ≤ S ^ 4 := (pow_one S).symm.trans_le (pow_le_pow_right₀ hS1 (by decide : 1 ≤ 4))
      have hS24 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 2 ≤ 4)
      have hgp := staticGaussianPot_pos x
      constructor
      · rw [pd_staticGaussianPot]
        split_ifs
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hgp]
          have : 2 * |x c| ≤ 64 * S ^ 4 := by linarith [hxi c]
          exact mul_le_mul_of_nonneg_right this hgp.le
      · rw [pd_pd_staticGaussianPot]
        split_ifs
        · rw [abs_zero]; positivity
        · rw [abs_mul, abs_of_pos hgp]
          have h1 : |-2 + 4 * x c * x d| ≤ 64 * S ^ 4 := by
            have t := abs_add_le (-2 : ℝ) (4 * x c * x d)
            have h2 : |(-2 : ℝ)| = 2 := by norm_num
            have h4 : |4 * x c * x d| = 4 * (|x c| * |x d|) := by
              rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            rw [h2, h4] at t
            have hm : |x c| * |x d| ≤ S ^ 2 := by
              rw [sq]; exact mul_le_mul (hxi c) (hxi d) (abs_nonneg _) (by positivity)
            have h1S4 : 1 ≤ S ^ 4 := by nlinarith
            linarith
          exact mul_le_mul_of_nonneg_right h1 hgp.le
        · rw [abs_mul, abs_of_pos hgp]
          have h1 : |0 + 4 * x c * x d| ≤ 64 * S ^ 4 := by
            rw [zero_add, mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have hm : |x c| * |x d| ≤ S ^ 2 := by
              rw [sq]; exact mul_le_mul (hxi c) (hxi d) (abs_nonneg _) (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right h1 hgp.le
    refine ⟨10000, by norm_num, fun x a b c d => ?_⟩
    have hcoeff : ∃ (α₀ : ℝ) (α : Fin 4 → Fin 4 → ℝ),
        |α₀| ≤ 8 ∧ (∀ i j, |α i j| ≤ 8) ∧
        (fun z => h z a b) = fun z =>
          α₀ * staticGaussianPot z +
            ∑ i : Fin 4, ∑ j : Fin 4, α i j * (z i * z j * staticGaussianPot z) := by
      have hexp : ∀ z : MinkowskiSpace,
          h z a b =
            ((if a = 0 ∧ b = 0 then -6 else if a = b then 2 else 0) : ℝ) * staticGaussianPot z +
            (if a = 0 ∧ b = 0 then 4 else 0) * (z 1 * z 1 * staticGaussianPot z +
              z 2 * z 2 * staticGaussianPot z + z 3 * z 3 * staticGaussianPot z) +
            (if a ≠ 0 ∧ b ≠ 0 then
              (if a = b then -4 else 0) * (z a * z b * staticGaussianPot z) +
              (if a ≠ b then -4 else 0) * (z a * z b * staticGaussianPot z) else 0) := by
        intro z
        unfold h staticGaussianStressPerturbation traceReversed
        rw [htr_bh]
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, bh,
          staticGaussianStressTraceReversed, Matrix.of_apply, minkowskiMat, minkowskiDiag]
        fin_cases a <;> fin_cases b <;> norm_num <;> ring
      refine ⟨if a = 0 ∧ b = 0 then -6 else if a = b then 2 else 0,
        fun i j =>
          (if a = 0 ∧ b = 0 ∧ i = j ∧ i ≠ 0 then 4 else 0) +
          (if a ≠ 0 ∧ b ≠ 0 ∧ i = a ∧ j = b then -4 else 0),
        ?_, ?_, funext fun z => ?_⟩
      · split_ifs <;> norm_num
      · intro i j; dsimp only; split_ifs <;> norm_num
      · rw [hexp z]
        simp only [Fin.sum_univ_four]
        fin_cases a <;> fin_cases b <;> norm_num <;> ring
    obtain ⟨α₀, α, hα₀, hα, heq⟩ := hcoeff
    have hsum_pd1 : pd c (fun z => h z a b) x =
        α₀ * pd c staticGaussianPot x +
          ∑ i : Fin 4, ∑ j : Fin 4, α i j * pd c (fun z => z i * z j * staticGaussianPot z) x := by
      have hdm : ∀ i j : Fin 4,
          DifferentiableAt ℝ (fun z : MinkowskiSpace => z i * z j * staticGaussianPot z) x :=
        fun i j => (((hp_sm i).mul (hp_sm j)).mul contDiff_staticGaussianPot).differentiable
          (by simp) x
      rw [heq, pd_add ((contDiff_staticGaussianPot.differentiable (by simp) x).const_mul α₀)
          (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
            (hdm i j).const_mul (α i j)) c,
        pd_const_mul α₀ (contDiff_staticGaussianPot.differentiable (by simp) x) c,
        pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ => (hdm i j).const_mul (α i j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum Finset.univ fun j _ => (hdm i j).const_mul (α i j)]
      exact Finset.sum_congr rfl fun j _ => pd_const_mul (α i j) (hdm i j) c
    have hsum_pd2 : pd c (pd d (fun z => h z a b)) x =
        α₀ * pd c (pd d staticGaussianPot) x +
          ∑ i : Fin 4, ∑ j : Fin 4,
            α i j * pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x := by
      have h1 : pd d (fun z => h z a b) = fun z =>
          α₀ * pd d staticGaussianPot z +
            ∑ i : Fin 4, ∑ j : Fin 4, α i j * pd d (fun w => w i * w j * staticGaussianPot w) z := by
        funext z
        have hdm : ∀ i j : Fin 4,
            DifferentiableAt ℝ (fun w : MinkowskiSpace => w i * w j * staticGaussianPot w) z :=
          fun i j => (((hp_sm i).mul (hp_sm j)).mul contDiff_staticGaussianPot).differentiable
            (by simp) z
        rw [heq, pd_add ((contDiff_staticGaussianPot.differentiable (by simp) z).const_mul α₀)
            (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
              (hdm i j).const_mul (α i j)) d,
          pd_const_mul α₀ (contDiff_staticGaussianPot.differentiable (by simp) z) d,
          pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ =>
            (hdm i j).const_mul (α i j)]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pd_sum Finset.univ fun j _ => (hdm i j).const_mul (α i j)]
        exact Finset.sum_congr rfl fun j _ => pd_const_mul (α i j) (hdm i j) d
      have hd0 : DifferentiableAt ℝ (pd d staticGaussianPot) x :=
        differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ contDiff_staticGaussianPot.contDiffOn d) (mem_univ x)
      have hdm2 : ∀ i j : Fin 4,
          DifferentiableAt ℝ (pd d (fun w : MinkowskiSpace => w i * w j * staticGaussianPot w)) x :=
        fun i j => differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ
            ((((hp_sm i).mul (hp_sm j)).mul contDiff_staticGaussianPot).contDiffOn) d) (mem_univ x)
      rw [h1, pd_add (hd0.const_mul α₀)
          (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
            (hdm2 i j).const_mul (α i j)) c,
        pd_const_mul α₀ hd0 c,
        pd_sum Finset.univ fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (hdm2 i j).const_mul (α i j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_sum Finset.univ fun j _ => (hdm2 i j).const_mul (α i j)]
      exact Finset.sum_congr rfl fun j _ => pd_const_mul (α i j) (hdm2 i j) c
    let G4 : ℝ := (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x
    have hG4_nn : 0 ≤ G4 := mul_nonneg (by positivity) (staticGaussianPot_pos x).le
    constructor
    · rw [hsum_pd1]
      refine (abs_add_le _ _).trans ?_
      have h0 : |α₀ * pd c staticGaussianPot x| ≤ 8 * (64 * G4) := by
        rw [abs_mul]
        have hcb : |pd c staticGaussianPot x| ≤ 64 * G4 := by
          simpa only [G4, mul_assoc] using (hconst_bd x c d).1
        exact mul_le_mul hα₀ hcb (abs_nonneg _) (by norm_num)
      have hS : |∑ i : Fin 4, ∑ j : Fin 4,
            α i j * pd c (fun z => z i * z j * staticGaussianPot z) x| ≤
          16 * (8 * (64 * G4)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin 4, |∑ j : Fin 4,
              α i j * pd c (fun z => z i * z j * staticGaussianPot z) x|
            ≤ ∑ i : Fin 4, ∑ j : Fin 4,
              |α i j * pd c (fun z => z i * z j * staticGaussianPot z) x| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 8 * (64 * G4) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have hle : |pd c (fun z => z i * z j * staticGaussianPot z) x| ≤ 64 * G4 := by
                simpa only [G4, mul_assoc] using (hterm_bd i j x c d).1
              exact mul_le_mul (hα i j) hle (abs_nonneg _) (by norm_num)
          _ = 16 * (8 * (64 * G4)) := by simp; ring
      have htot : 8 * (64 * G4) + 16 * (8 * (64 * G4)) ≤ 10000 * G4 := by linarith
      calc |α₀ * pd c staticGaussianPot x| +
            |∑ i : Fin 4, ∑ j : Fin 4, α i j * pd c (fun z => z i * z j * staticGaussianPot z) x|
          ≤ 8 * (64 * G4) + 16 * (8 * (64 * G4)) := add_le_add h0 hS
        _ ≤ 10000 * G4 := htot
        _ = 10000 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
            dsimp only [G4]; ring
    · rw [hsum_pd2]
      refine (abs_add_le _ _).trans ?_
      have h0 : |α₀ * pd c (pd d staticGaussianPot) x| ≤ 8 * (64 * G4) := by
        rw [abs_mul]
        have hcb : |pd c (pd d staticGaussianPot) x| ≤ 64 * G4 := by
          simpa only [G4, mul_assoc] using (hconst_bd x c d).2
        exact mul_le_mul hα₀ hcb (abs_nonneg _) (by norm_num)
      have hS : |∑ i : Fin 4, ∑ j : Fin 4,
            α i j * pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x| ≤
          16 * (8 * (64 * G4)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin 4, |∑ j : Fin 4,
              α i j * pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x|
            ≤ ∑ i : Fin 4, ∑ j : Fin 4,
              |α i j * pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, 8 * (64 * G4) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have hle : |pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x| ≤ 64 * G4 := by
                simpa only [G4, mul_assoc] using (hterm_bd i j x c d).2
              exact mul_le_mul (hα i j) hle (abs_nonneg _) (by norm_num)
          _ = 16 * (8 * (64 * G4)) := by simp; ring
      have htot : 8 * (64 * G4) + 16 * (8 * (64 * G4)) ≤ 10000 * G4 := by linarith
      calc |α₀ * pd c (pd d staticGaussianPot) x| +
            |∑ i : Fin 4, ∑ j : Fin 4,
              α i j * pd c (pd d (fun z => z i * z j * staticGaussianPot z)) x|
          ≤ 8 * (64 * G4) + 16 * (8 * (64 * G4)) := add_le_add h0 hS
        _ ≤ 10000 * G4 := htot
        _ = 10000 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
            dsimp only [G4]; ring
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hpoly_pd_bd
  have hadm : OpenStep_L07_AdmissiblePerturbation h := by
    refine ⟨hh_sm, hh_symm, fun g s => ?_, fun g => ?_⟩
    · obtain ⟨C, hC_nn, hC⟩ := staticGaussian_poly_plane_decay 4 g s
      refine ⟨M₀ * C, fun y a b c d => ?_⟩
      have h1y : (1 + ‖y‖) ^ 2 ≤ (1 + ‖y‖) ^ 3 := by
        have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
        nlinarith
      constructor
      · calc |pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ M₀ * ((1 + |LinearizedAreaIdentity.poincareEdgeParam g s y 0| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 1| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 2| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 3|) ^ 4 *
                staticGaussianPot (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
              simpa only [mul_assoc] using (hM₀ _ a b c d).1
          _ ≤ M₀ * (C / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left (hC y) hM₀_nn
          _ = M₀ * C / (1 + ‖y‖) ^ 3 := by ring
          _ ≤ M₀ * C / (1 + ‖y‖) ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hM₀_nn hC_nn) (by positivity) h1y
      · calc |pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ M₀ * ((1 + |LinearizedAreaIdentity.poincareEdgeParam g s y 0| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 1| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 2| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 3|) ^ 4 *
                staticGaussianPot (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
              simpa only [mul_assoc] using (hM₀ _ a b c d).2
          _ ≤ M₀ * (C / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left (hC y) hM₀_nn
          _ = M₀ * C / (1 + ‖y‖) ^ 3 := by ring
    · obtain ⟨K, hK_nn, hK⟩ := staticGaussian_poly_exp_half_bound 4 g
      let k := LinearizedAreaIdentity.poincareNullDir g
      have hcont : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2)) k k) := by
        have hric : Continuous (LinearizedAreaIdentity.linRicciMatrix h) :=
          continuous_pi fun a => continuous_pi fun b =>
            continuousOn_univ.mp
              (PlanesToLinearizedEinstein.smooth_linRicciMatrix isOpen_univ hh_sm a b).continuousOn
        have hstd : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
            LinearizedAreaIdentity.stdEdgeParam z.1 z.2) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_fst
            · exact continuous_fst
            · exact (continuous_apply 0).comp continuous_snd
            · exact (continuous_apply 1).comp continuous_snd
        have hp : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
            LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) :=
          ((Matrix.mulVecLin (sl2c_to_lorentz g.2).val).toContinuousLinearMap.continuous.comp
            hstd).add continuous_const
        have hexp : (fun z : ℝ × (Fin 2 → ℝ) =>
            quad (LinearizedAreaIdentity.linRicciMatrix h
                (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2)) k k) =
            fun z => ∑ a : Fin 4, ∑ b : Fin 4,
              k a * (LinearizedAreaIdentity.linRicciMatrix h
                (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) a b * k b) := by
          funext z; simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [hexp]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul
            (((continuous_apply b).comp ((continuous_apply a).comp (hric.comp hp))).mul
              continuous_const)
      have hmink (a : Fin 4) : |minkowskiMat (d := 4) a a| = 1 := by
        fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
      refine ((staticGaussian_exp_half_hyperplane_integrable g).const_mul
        (128 * ‖k‖ ^ 2 * M₀ * K)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      let x := LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2
      let B : ℝ := M₀ * K * Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))
      have hpd2_x : ∀ a b c d : Fin 4, |pd c (pd d (fun w => h w a b)) x| ≤ B := fun a b c d => by
        calc |pd c (pd d (fun w => h w a b)) x|
            ≤ M₀ * ((1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x) := by
              simpa only [mul_assoc] using (hM₀ x a b c d).2
          _ ≤ M₀ * (K * Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))) :=
              mul_le_mul_of_nonneg_left (hK z.1 z.2) hM₀_nn
          _ = B := by dsimp only [B]; ring
      have hric_bd : ∀ b d : Fin 4, |linRicci h b d x| ≤ 8 * B := fun b d => by
        unfold linRicci
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ a : Fin 4, |linRiemann h a b a d x|
            ≤ ∑ _a : Fin 4, 2 * B := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [linRiemann_formula isOpen_univ hh_sm (mem_univ x) a b a d,
                abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hmink a, mul_one]
              have t1 := abs_add_le
                (pd a (pd b (fun w => h w d a)) x - pd a (pd a (fun w => h w d b)) x -
                  pd d (pd b (fun w => h w a a)) x)
                (pd d (pd a (fun w => h w a b)) x)
              have t2 := abs_sub
                (pd a (pd b (fun w => h w d a)) x - pd a (pd a (fun w => h w d b)) x)
                (pd d (pd b (fun w => h w a a)) x)
              have t3 := abs_sub
                (pd a (pd b (fun w => h w d a)) x)
                (pd a (pd a (fun w => h w d b)) x)
              linarith [hpd2_x d a a b, hpd2_x d b a a, hpd2_x a a d b, hpd2_x a b d a]
          _ = 8 * B := by simp; ring
      have hk_bd (a : Fin 4) : |k a| ≤ ‖k‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm k a
      rw [Real.norm_eq_abs]
      have hq_exp : quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
          ∑ a : Fin 4, ∑ b : Fin 4, k a * (linRicci h a b x * k b) := by
        simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum,
          LinearizedAreaIdentity.linRicciMatrix, Matrix.of_apply]
      rw [hq_exp]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a : Fin 4, |∑ b : Fin 4, k a * (linRicci h a b x * k b)|
          ≤ ∑ a : Fin 4, ∑ b : Fin 4, |k a * (linRicci h a b x * k b)| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ‖k‖ * (8 * B * ‖k‖) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (hk_bd a)
              (mul_le_mul (hric_bd a b) (hk_bd b) (abs_nonneg _) (by positivity))
              (by positivity) (norm_nonneg k)
        _ = 128 * ‖k‖ ^ 2 * M₀ * K * Real.exp (-(1 / 2) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) := by
            dsimp only [B]; simp; ring
  exact ⟨hadm, hgauge, hstat, hEin00, hEin_sp_sum, hR_eq, hlap_newt0⟩

private theorem pullback_admissible_harmonic_vacuum (g₀ : PoincareCover)
    {h₀ : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₀ : OpenStep_L07_AdmissiblePerturbation h₀)
    (hgauge₀ : OpenStep_HarmonicGauge h₀)
    (hvac₀ : ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h₀ a b x = 0) :
    let h := LinearizedAreaIdentity.pullbackPerturbation g₀ h₀
    OpenStep_L07_AdmissiblePerturbation h ∧
    OpenStep_HarmonicGauge h ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0) := by
  intro h
  let Λ₀ := sl2c_to_lorentz g₀.2
  have haff_sm : ContDiff ℝ ∞ (fun z : MinkowskiSpace => Λ₀.val *ᵥ z + g₀.1) :=
    (Matrix.mulVecLin Λ₀.val).toContinuousLinearMap.contDiff.add contDiff_const
  have hsm : Smooth Set.univ h := by
    intro a b
    have heq : (fun z => h z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, Λ₀.val μ a * Λ₀.val ν b * h₀ (Λ₀.val *ᵥ z + g₀.1) μ ν := by
      funext z
      simp only [h, LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul, Λ₀]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [heq]
    exact (ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
      contDiff_const.mul ((contDiffOn_univ.1 (hh₀.smooth μ ν)).comp haff_sm)).contDiffOn
  have hsymm : ∀ x, (h x)ᵀ = h x := fun x => by
    unfold h LinearizedAreaIdentity.pullbackPerturbation
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hh₀.symm,
      Matrix.mul_assoc]
  have hpd_aff : ∀ {f : MinkowskiSpace → ℝ} {x : MinkowskiSpace},
      DifferentiableAt ℝ f (Λ₀.val *ᵥ x + g₀.1) → ∀ c : Fin 4,
      pd c (fun z => f (Λ₀.val *ᵥ z + g₀.1)) x =
        ∑ α : Fin 4, Λ₀.val α c * pd α f (Λ₀.val *ᵥ x + g₀.1) := by
    intro f x hf c
    let A : MinkowskiSpace →L[ℝ] MinkowskiSpace := (Matrix.mulVecLin Λ₀.val).toContinuousLinearMap
    have hA : HasFDerivAt (fun z => Λ₀.val *ᵥ z + g₀.1) A x := by
      simpa [A] using A.hasFDerivAt.fun_add (hasFDerivAt_const g₀.1 x)
    have hcomp := hf.hasFDerivAt.comp x hA
    change fderiv ℝ (f ∘ fun z => Λ₀.val *ᵥ z + g₀.1) x (Pi.single c 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hvec : A (Pi.single c (1 : ℝ)) = ∑ α : Fin 4, Λ₀.val α c • Pi.single α (1 : ℝ) := by
      ext i; simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvec, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul, pd]
  have hpd1_pb : ∀ (a b c : Fin 4) (x : MinkowskiSpace),
      pd c (fun z => h z a b) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α c *
            pd α (fun w => h₀ w μ ν) (Λ₀.val *ᵥ x + g₀.1) := by
    intro a b c x
    have heq : (fun z => h z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, Λ₀.val μ a * Λ₀.val ν b * h₀ (Λ₀.val *ᵥ z + g₀.1) μ ν := by
      funext z
      simp only [h, LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul, Λ₀]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have hd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => h₀ (Λ₀.val *ᵥ z + g₀.1) μ ν) x :=
      fun μ ν => ((contDiffOn_univ.1 (hh₀.smooth μ ν)).comp haff_sm).differentiable (by simp) x
    rw [heq, pd_sum Finset.univ fun μ _ => DifferentiableAt.fun_sum fun ν _ => (hd μ ν).const_mul _]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pd_sum Finset.univ fun ν _ => (hd μ ν).const_mul _]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd_const_mul _ (hd μ ν) c,
      hpd_aff (hh₀.smooth.apply_differentiableAt isOpen_univ (mem_univ _) μ ν) c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  have hpd2_pb : ∀ (a b c d : Fin 4) (x : MinkowskiSpace),
      pd c (pd d (fun z => h z a b)) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α d * Λ₀.val β c *
            pd β (pd α (fun w => h₀ w μ ν)) (Λ₀.val *ᵥ x + g₀.1) := by
    intro a b c d x
    have h1 : pd d (fun z => h z a b) = fun z =>
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α d *
            pd α (fun w => h₀ w μ ν) (Λ₀.val *ᵥ z + g₀.1) := funext (hpd1_pb a b d)
    have hd : ∀ μ ν α : Fin 4,
        DifferentiableAt ℝ (fun z => pd α (fun w => h₀ w μ ν) (Λ₀.val *ᵥ z + g₀.1)) x :=
      fun μ ν α =>
        ((contDiffOn_univ.1 (smooth_pd isOpen_univ (hh₀.smooth μ ν) α)).comp haff_sm).differentiable
          (by simp) x
    rw [h1, pd_sum Finset.univ fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      DifferentiableAt.fun_sum fun α _ => (hd μ ν α).const_mul _]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pd_sum Finset.univ fun ν _ => DifferentiableAt.fun_sum fun α _ => (hd μ ν α).const_mul _]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd_sum Finset.univ fun α _ => (hd μ ν α).const_mul _]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_const_mul _ (hd μ ν α) c,
      hpd_aff (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hh₀.smooth μ ν) α) (mem_univ _)) c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hric0_zero : ∀ (x : MinkowskiSpace) (a b : Fin 4), linRicci h₀ a b x = 0 := by
    intro x a b
    have htrG : ∑ i : Fin 4, minkowskiMat (d := 4) i i * linEinstein h₀ i i x =
        -linScalarCurvature h₀ x := by
      unfold linEinstein
      have hdiag : ∀ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j * linRicci h₀ i j x =
          minkowskiMat (d := 4) i i * linRicci h₀ i i x := fun i => by
        rw [Finset.sum_eq_single i]
        · intro j _ hji; rw [minkowskiMat_offdiag (Ne.symm hji), zero_mul]
        · simp
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h4 : ∑ i : Fin 4, minkowskiMat (d := 4) i i *
          (linScalarCurvature h₀ x / 2 * minkowskiMat (d := 4) i i) =
          2 * linScalarCurvature h₀ x := by
        simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte,
          Fin.reduceEq]
        ring
      have hsumR : ∑ i : Fin 4, minkowskiMat (d := 4) i i * linRicci h₀ i i x =
          linScalarCurvature h₀ x := by
        unfold linScalarCurvature
        exact Finset.sum_congr rfl fun i _ => (hdiag i).symm
      rw [h4, hsumR]; ring
    have hR0 : linScalarCurvature h₀ x = 0 := by
      simp only [hvac₀, mul_zero, Finset.sum_const_zero] at htrG
      linarith
    have hE := hvac₀ x a b
    unfold linEinstein at hE
    rw [hR0, zero_div, zero_mul, sub_zero] at hE
    exact hE
  have hric_zero : ∀ (x : MinkowskiSpace) (a b : Fin 4), linRicci h a b x = 0 := by
    intro x a b
    have hm := LinearizedAreaIdentity.linRicciMatrix_pullbackPerturbation hh₀.smooth g₀ x
    have h0 : LinearizedAreaIdentity.linRicciMatrix h₀ (Λ₀.val *ᵥ x + g₀.1) = 0 := by
      ext i j; exact hric0_zero _ i j
    have h1 : LinearizedAreaIdentity.linRicciMatrix h x = 0 := by
      rw [hm, h0, Matrix.mul_zero, Matrix.zero_mul]
    exact congrFun (congrFun h1 a) b
  have hEin_zero : ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0 := by
    intro x a b
    unfold linEinstein linScalarCurvature
    simp [hric_zero]
  have hpoinc_mul : ∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      Λ₀.val *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y + g₀.1 =
        LinearizedAreaIdentity.poincareEdgeParam (g₀ * g) s y := by
    intro g s y
    change Λ₀.val *ᵥ ((sl2c_to_lorentz g.2).val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y + g.1) +
        g₀.1 =
      (sl2c_to_lorentz (g₀.2 * g.2)).val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y +
        (g₀.1 + lorentzAction (sl2c_to_lorentz g₀.2) g.1)
    rw [map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    unfold lorentzAction
    abel
  have hadm : OpenStep_L07_AdmissiblePerturbation h := by
    refine ⟨hsm, hsymm, fun g s => ?_, fun g => ?_⟩
    · obtain ⟨C, hC⟩ := hh₀.plane_deriv_decay (g₀ * g) s
      let C₁ : ℝ := max C 0
      let L : ℝ := 1 + ∑ i : Fin 4, ∑ j : Fin 4, |Λ₀.val i j|
      have hL_ge : ∀ i j : Fin 4, |Λ₀.val i j| ≤ L := fun i j => by
        have h1 : |Λ₀.val i j| ≤ ∑ j' : Fin 4, |Λ₀.val i j'| :=
          Finset.single_le_sum (f := fun j' : Fin 4 => |Λ₀.val i j'|)
            (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ j' : Fin 4, |Λ₀.val i j'|) ≤ ∑ i' : Fin 4, ∑ j' : Fin 4, |Λ₀.val i' j'| :=
          Finset.single_le_sum (f := fun i' : Fin 4 => ∑ j' : Fin 4, |Λ₀.val i' j'|)
            (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i)
        dsimp only [L]; linarith
      have hL1 : 1 ≤ L := by
        dsimp only [L]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (Λ₀.val i j)]
      refine ⟨256 * L ^ 4 * C₁, fun y a b c d => ?_⟩
      have hpos2 : 0 < (1 + ‖y‖) ^ 2 := by positivity
      have hpos3 : 0 < (1 + ‖y‖) ^ 3 := by positivity
      constructor
      · rw [hpd1_pb, hpoinc_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ μ : Fin 4, |∑ ν : Fin 4, ∑ α : Fin 4,
              Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α c *
                pd α (fun w => h₀ w μ ν) (LinearizedAreaIdentity.poincareEdgeParam (g₀ * g) s y)|
            ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              |Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α c *
                pd α (fun w => h₀ w μ ν) (LinearizedAreaIdentity.poincareEdgeParam (g₀ * g) s y)| :=
              Finset.sum_le_sum fun μ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun ν _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, ∑ _α : Fin 4, L ^ 4 * (C₁ / (1 + ‖y‖) ^ 2) := by
              refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
                Finset.sum_le_sum fun α _ => ?_
              rw [abs_mul, abs_mul, abs_mul]
              have hcoef : |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α c| ≤ L ^ 4 := by
                have h3 : |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α c| ≤ L * L * L :=
                  mul_le_mul (mul_le_mul (hL_ge μ a) (hL_ge ν b) (abs_nonneg _) (by positivity))
                    (hL_ge α c) (abs_nonneg _) (by positivity)
                calc |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α c|
                    ≤ L * L * L := h3
                  _ = L ^ 3 := by ring
                  _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by decide : 3 ≤ 4)
              have hb := (hC y μ ν α 0).1.trans
                (div_le_div_of_nonneg_right (le_max_left C 0) hpos2.le)
              exact mul_le_mul hcoef hb (abs_nonneg _) (by positivity)
          _ ≤ 256 * L ^ 4 * C₁ / (1 + ‖y‖) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hnn : 0 ≤ L ^ 4 * C₁ / (1 + ‖y‖) ^ 2 := by positivity
              have heq1 : (4 : ℝ) * (4 * (4 * (L ^ 4 * (C₁ / (1 + ‖y‖) ^ 2)))) =
                  64 * (L ^ 4 * C₁ / (1 + ‖y‖) ^ 2) := by ring
              have heq2 : 256 * L ^ 4 * C₁ / (1 + ‖y‖) ^ 2 =
                  256 * (L ^ 4 * C₁ / (1 + ‖y‖) ^ 2) := by ring
              linarith
      · rw [hpd2_pb, hpoinc_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ μ : Fin 4, |∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α d * Λ₀.val β c *
                pd β (pd α (fun w => h₀ w μ ν))
                  (LinearizedAreaIdentity.poincareEdgeParam (g₀ * g) s y)|
            ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              |Λ₀.val μ a * Λ₀.val ν b * Λ₀.val α d * Λ₀.val β c *
                pd β (pd α (fun w => h₀ w μ ν))
                  (LinearizedAreaIdentity.poincareEdgeParam (g₀ * g) s y)| :=
              Finset.sum_le_sum fun μ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun ν _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun α _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, ∑ _α : Fin 4, ∑ _β : Fin 4,
                L ^ 4 * (C₁ / (1 + ‖y‖) ^ 3) := by
              refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
                Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_mul]
              have hcoef : |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α d| * |Λ₀.val β c| ≤ L ^ 4 := by
                have h3 : |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α d| ≤ L * L * L :=
                  mul_le_mul (mul_le_mul (hL_ge μ a) (hL_ge ν b) (abs_nonneg _) (by positivity))
                    (hL_ge α d) (abs_nonneg _) (by positivity)
                calc |Λ₀.val μ a| * |Λ₀.val ν b| * |Λ₀.val α d| * |Λ₀.val β c|
                    ≤ (L * L * L) * L := mul_le_mul h3 (hL_ge β c) (abs_nonneg _) (by positivity)
                  _ = L ^ 4 := by ring
              have hb := (hC y μ ν β α).2.trans
                (div_le_div_of_nonneg_right (le_max_left C 0) hpos3.le)
              exact mul_le_mul hcoef hb (abs_nonneg _) (by positivity)
          _ = 256 * L ^ 4 * C₁ / (1 + ‖y‖) ^ 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · have h0 : (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
        funext z
        have hm : LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) = 0 := by
          ext a b; exact hric_zero _ a b
        rw [hm]; simp [quad]
      rw [h0]; exact integrable_zero _ _ _
  have htr_pb : ∀ x, metricTraceFlat h x = metricTraceFlat h₀ (Λ₀.val *ᵥ x + g₀.1) := by
    intro x
    have hη := lorentz_mul_minkowski_transpose Λ₀
    have hη_entry : ∀ μ ν : Fin 4,
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val ν a =
          minkowskiMat (d := 4) μ ν := fun μ ν => by
      have he := congrFun (congrFun hη μ) ν
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq] at he ⊢
      linarith
    rw [metricTraceFlat_eq_diag]
    have h1 : ∑ a : Fin 4, minkowskiMat (d := 4) a a * h x a a =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ a : Fin 4, minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val ν a) *
            h₀ (Λ₀.val *ᵥ x + g₀.1) μ ν := by
      have hexp : ∀ a : Fin 4, minkowskiMat (d := 4) a a * h x a a =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val ν a *
              h₀ (Λ₀.val *ᵥ x + g₀.1) μ ν := fun a => by
        simp only [h, LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, Λ₀]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_mul]
    rw [h1]
    simp_rw [hη_entry]
    rfl
  have htrrev_pb : ∀ x, traceReversed h x =
      Λ₀.valᵀ * traceReversed h₀ (Λ₀.val *ᵥ x + g₀.1) * Λ₀.val := by
    intro x
    unfold traceReversed
    rw [htr_pb x]
    have hη : Λ₀.valᵀ * minkowskiMat (d := 4) * Λ₀.val = minkowskiMat (d := 4) := by
      rw [PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric]; exact Λ₀.property.1
    simp only [h, LinearizedAreaIdentity.pullbackPerturbation, Λ₀, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hη]
  have hgauge : OpenStep_HarmonicGauge h := by
    intro x d
    have hη_entry : ∀ μ α : Fin 4,
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val α a =
          minkowskiMat (d := 4) μ α := fun μ α => by
      have he := congrFun (congrFun (lorentz_mul_minkowski_transpose Λ₀) μ) α
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq] at he ⊢
      linarith
    have htr0_sm := smooth_traceReversed hh₀.smooth
    have hpd_tr : ∀ a : Fin 4, pd a (fun z => traceReversed h z a d) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          Λ₀.val μ a * Λ₀.val ν d * Λ₀.val α a *
            pd α (fun w => traceReversed h₀ w μ ν) (Λ₀.val *ᵥ x + g₀.1) := by
      intro a
      have heq : (fun z => traceReversed h z a d) =
          fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
            Λ₀.val μ a * Λ₀.val ν d * traceReversed h₀ (Λ₀.val *ᵥ z + g₀.1) μ ν := by
        funext z
        rw [htrrev_pb z]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      have hd : ∀ μ ν : Fin 4,
          DifferentiableAt ℝ (fun z => traceReversed h₀ (Λ₀.val *ᵥ z + g₀.1) μ ν) x :=
        fun μ ν => ((contDiffOn_univ.1 (htr0_sm μ ν)).comp haff_sm).differentiable (by simp) x
      rw [heq, pd_sum Finset.univ fun μ _ => DifferentiableAt.fun_sum fun ν _ => (hd μ ν).const_mul _]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_sum Finset.univ fun ν _ => (hd μ ν).const_mul _]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pd_const_mul _ (hd μ ν) a,
        hpd_aff (htr0_sm.apply_differentiableAt isOpen_univ (mem_univ _) μ ν) a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [lorenzDiv_eq_diag]
    have hstep : ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (fun z => traceReversed h z a d) x =
        ∑ ν : Fin 4, Λ₀.val ν d * lorenzDiv h₀ ν (Λ₀.val *ᵥ x + g₀.1) := by
      simp_rw [hpd_tr, Finset.mul_sum]
      calc ∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            minkowskiMat (d := 4) a a * (Λ₀.val μ a * Λ₀.val ν d * Λ₀.val α a *
              pd α (fun w => traceReversed h₀ w μ ν) (Λ₀.val *ᵥ x + g₀.1))
          = ∑ μ : Fin 4, ∑ a : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val α a *
              (Λ₀.val ν d * pd α (fun w => traceReversed h₀ w μ ν) (Λ₀.val *ᵥ x + g₀.1)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            (∑ a : Fin 4, minkowskiMat (d := 4) a a * Λ₀.val μ a * Λ₀.val α a) *
              (Λ₀.val ν d * pd α (fun w => traceReversed h₀ w μ ν) (Λ₀.val *ᵥ x + g₀.1)) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ ν : Fin 4, Λ₀.val ν d * lorenzDiv h₀ ν (Λ₀.val *ᵥ x + g₀.1) := by
            simp_rw [hη_entry]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => ?_
            unfold lorenzDiv
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α _ => by ring
    rw [hstep]
    exact Finset.sum_eq_zero fun ν _ => by rw [hgauge₀, mul_zero]
  exact ⟨hadm, hgauge, hEin_zero⟩

private theorem boost23SL2C_col0 (μ : Fin 4) :
    (sl2c_to_lorentz boost23SL2C).val μ 0 = (![21 / 8, 0, -(1 / 2), 19 / 8] : MinkowskiSpace) μ := by
  change sl2cToLorentzMatrix boost23SL2C μ 0 = _
  unfold sl2cToLorentzMatrix sl2cAct toHermitian2 fromHermitian2 boost23SL2C
  fin_cases μ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> norm_num

private theorem boostedVacuumGW_pd00_pos :
    0 < pd 0 (pd 0 (fun z => boostedVacuumGW z 0 0)) 0 := by
  let Λ := (sl2c_to_lorentz boost23SL2C).val
  let c : MinkowskiSpace := ![21 / 8, 0, -(1 / 2), 19 / 8]
  have hcol : ∀ μ : Fin 4, Λ μ 0 = c μ := boost23SL2C_col0
  let freq : PauliJordan.Momentum → ℝ := fun k => ∑ μ : Fin 4, c μ * gwMomentum4 k μ
  let P : PauliJordan.Momentum → ℝ := fun k => quad (gwPolarization k) c c
  have hfreq_cont : Continuous freq := by
    have hgm : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwMomentum4 k μ) := fun μ => by
      fin_cases μ
      · exact continuous_const.mul continuous_norm
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
      · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    have hsum4 : freq = fun k => c 0 * gwMomentum4 k 0 + c 1 * gwMomentum4 k 1 +
        c 2 * gwMomentum4 k 2 + c 3 * gwMomentum4 k 3 := by
      funext k; simp only [freq, Fin.sum_univ_four]
    rw [hsum4]
    exact (((continuous_const.mul (hgm 0)).add (continuous_const.mul (hgm 1))).add
      (continuous_const.mul (hgm 2))).add (continuous_const.mul (hgm 3))
  have hP_cont : Continuous P := by
    have hu : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecU k μ) := fun μ => by
      fin_cases μ
      · exact continuous_const
      · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg
      · exact continuous_const
    have hv : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecV k μ) := fun μ => by
      fin_cases μ
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).mul
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
      · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)).neg
    have hpol : ∀ a b : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwPolarization k a b) :=
      fun a b => ((hu a).mul (hv b)).add ((hv a).mul (hu b))
    have hexp : P = fun k => ∑ a : Fin 4, ∑ b : Fin 4, c a * (gwPolarization k a b * c b) := by
      funext k; simp only [P, quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrow : ∀ a : Fin 4, Continuous (fun k : PauliJordan.Momentum =>
        ∑ b : Fin 4, c a * (gwPolarization k a b * c b)) := fun a => by
      have hr : (fun k : PauliJordan.Momentum => ∑ b : Fin 4, c a * (gwPolarization k a b * c b)) =
          fun k => c a * (gwPolarization k a 0 * c 0) + c a * (gwPolarization k a 1 * c 1) +
            c a * (gwPolarization k a 2 * c 2) + c a * (gwPolarization k a 3 * c 3) := by
        funext k; simp only [Fin.sum_univ_four]
      rw [hr]
      exact (((continuous_const.mul ((hpol a 0).mul continuous_const)).add
        (continuous_const.mul ((hpol a 1).mul continuous_const))).add
        (continuous_const.mul ((hpol a 2).mul continuous_const))).add
        (continuous_const.mul ((hpol a 3).mul continuous_const))
    have hP4 : P = fun k => (∑ b : Fin 4, c 0 * (gwPolarization k 0 b * c b)) +
        (∑ b : Fin 4, c 1 * (gwPolarization k 1 b * c b)) +
        (∑ b : Fin 4, c 2 * (gwPolarization k 2 b * c b)) +
        (∑ b : Fin 4, c 3 * (gwPolarization k 3 b * c b)) := by
      rw [hexp]; funext k; simp only [Fin.sum_univ_four]
    rw [hP4]
    exact (((hrow 0).add (hrow 1)).add (hrow 2)).add (hrow 3)
  have hline_eq : ∀ t : ℝ, boostedVacuumGW (t • Pi.single 0 1) 0 0 =
      ∫ k : PauliJordan.Momentum, gwBump k * Real.cos (t * freq k) * P k := by
    intro t
    have hvec : Λ *ᵥ (t • Pi.single 0 (1 : ℝ)) = t • c := by
      ext μ
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
        Pi.single_apply, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, mul_one, hcol]
      ring
    have hphase : ∀ k : PauliJordan.Momentum,
        ∑ μ : Fin 4, (t • c) μ * gwMomentum4 k μ = t * freq k := fun k => by
      dsimp only [freq]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hint_ab : ∀ a b : Fin 4, Integrable (fun k : PauliJordan.Momentum =>
        c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b)) volume := fun a b => by
      have hpol_c : Continuous (fun k : PauliJordan.Momentum => gwPolarization k a b) := by
        have hu : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecU k μ) := fun μ => by
          fin_cases μ
          · exact continuous_const
          · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg
          · exact continuous_const
        have hv : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecV k μ) := fun μ => by
          fin_cases μ
          · exact continuous_const
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).mul
              (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
          · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)).neg
        exact ((hu a).mul (hv b)).add ((hv a).mul (hu b))
      have hc : Continuous (fun k : PauliJordan.Momentum =>
          c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b)) :=
        continuous_const.mul ((gwBump.continuous.mul
          (Real.continuous_cos.comp (continuous_const.mul hfreq_cont))).mul hpol_c)
      have hcs : HasCompactSupport (fun k : PauliJordan.Momentum =>
          c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b)) :=
        HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport fun k hk =>
          subset_closure fun h0 => hk (by simp [h0])
      exact hc.integrable_of_hasCompactSupport hcs
    change (Λᵀ * localizedVacuumGW (Λ *ᵥ (t • Pi.single 0 1) + 0) * Λ) 0 0 = _
    rw [add_zero, hvec]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, localizedVacuumGW, Matrix.of_apply,
      hphase, Finset.sum_mul]
    have hpull : ∀ a b : Fin 4,
        c a * (∫ k : PauliJordan.Momentum,
            gwBump k * Real.cos (t * freq k) * gwPolarization k a b) * c b =
          ∫ k : PauliJordan.Momentum,
            c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b) := fun a b => by
      rw [mul_comm _ (c b), ← mul_assoc, mul_comm (c b) (c a), ← integral_const_mul]
    simp_rw [hpull]
    rw [Finset.sum_comm]
    have hsum1 : ∀ a : Fin 4,
        ∑ b : Fin 4, ∫ k : PauliJordan.Momentum,
            c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b) =
          ∫ k : PauliJordan.Momentum, ∑ b : Fin 4,
            c a * c b * (gwBump k * Real.cos (t * freq k) * gwPolarization k a b) := fun a =>
      (integral_finsetSum Finset.univ fun b _ => hint_ab a b).symm
    simp_rw [hsum1]
    rw [← integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hint_ab a b]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only [P, quad, dotProduct, Matrix.mulVec]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hsm_pb : Smooth Set.univ boostedVacuumGW :=
    (pullback_admissible_harmonic_vacuum (0, boost23SL2C)
      (admissible_of_existence
        (LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible 1 one_pos 1).1)
      (LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible 1 one_pos 1).2.1
      (LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible 1 one_pos 1).2.2.2.1).1.smooth
  have hpd0_line : ∀ t : ℝ,
      pd 0 (fun z => boostedVacuumGW z 0 0) (t • Pi.single 0 1) =
        deriv (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) t := by
    intro t
    rw [pd_eq_deriv_line (hsm_pb.apply_differentiableAt isOpen_univ (mem_univ _) 0 0) 0]
    have hshift : (fun s : ℝ => boostedVacuumGW (t • Pi.single 0 1 + s • Pi.single 0 1) 0 0) =
        (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) ∘ (fun s => t + s) := by
      funext s; simp [add_smul]
    rw [hshift]
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) t :=
      ((contDiffOn_univ.1 (hsm_pb 0 0)).comp
        (contDiff_id.smul (contDiff_const (c := (Pi.single 0 (1 : ℝ) : MinkowskiSpace))))).differentiable
        (by simp) t
    have hdiff0 : HasDerivAt (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0)
        (deriv (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) t) (t + 0) := by
      simpa only [add_zero] using hdiff.hasDerivAt
    have hc := hdiff0.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add t)
    have hcd := hc.deriv
    rw [mul_one] at hcd
    exact hcd
  have hpd00_eq : pd 0 (pd 0 (fun z => boostedVacuumGW z 0 0)) 0 =
      deriv (deriv (fun t : ℝ => boostedVacuumGW (t • Pi.single 0 1) 0 0)) 0 := by
    rw [pd_eq_deriv_line (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (hsm_pb 0 0) 0) (mem_univ 0)) 0]
    have heq : (fun t : ℝ => pd 0 (fun z => boostedVacuumGW z 0 0) (0 + t • Pi.single 0 1)) =
        deriv (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) := by
      funext t; rw [zero_add, hpd0_line t]
    rw [heq]
  have hbound_fn : ∀ (n : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ k : PauliJordan.Momentum,
      |gwBump k * (freq k) ^ n * P k| ≤
        Set.indicator (Metric.closedBall gwCenter 1) (fun _ => M) k := by
    intro n
    have hcont : Continuous (fun k : PauliJordan.Momentum => |gwBump k * (freq k) ^ n * P k|) :=
      ((gwBump.continuous.mul (hfreq_cont.pow n)).mul hP_cont).abs
    obtain ⟨M, hM⟩ := (isCompact_closedBall gwCenter 1).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun k => ?_⟩
    by_cases hk : k ∈ Metric.closedBall gwCenter 1
    · rw [Set.indicator_of_mem hk]
      exact (by simpa [Real.norm_eq_abs] using hM k hk : |gwBump k * (freq k) ^ n * P k| ≤ M).trans
        (le_max_left _ _)
    · rw [Set.indicator_of_notMem hk]
      have hlt : gwBump.rOut < dist k gwCenter := by
        simpa [Metric.mem_closedBall, gwBump] using hk
      have h0 : gwBump k = 0 := gwBump.zero_of_le_dist hlt.le
      simp [h0]
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hbound_fn 1
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hbound_fn 2
  have hB₁_int : Integrable (Set.indicator (Metric.closedBall gwCenter 1) (fun _ => M₁)) volume :=
    (integrableOn_const (measure_closedBall_lt_top (x := gwCenter) (r := 1)).ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hB₂_int : Integrable (Set.indicator (Metric.closedBall gwCenter 1) (fun _ => M₂)) volume :=
    (integrableOn_const (measure_closedBall_lt_top (x := gwCenter) (r := 1)).ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0)
      (∫ k : PauliJordan.Momentum, -(gwBump k * Real.sin (t * freq k) * freq k * P k)) t := by
    intro t
    have hfun : (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) =
        fun s => ∫ k : PauliJordan.Momentum, gwBump k * Real.cos (s * freq k) * P k :=
      funext hline_eq
    rw [hfun]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (x₀ := t) (s := Set.univ)
      (F := fun s k => gwBump k * Real.cos (s * freq k) * P k)
      (F' := fun s k => -(gwBump k * Real.sin (s * freq k) * freq k * P k))
      (bound := Set.indicator (Metric.closedBall gwCenter 1) (fun _ => M₁))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s =>
        ((gwBump.continuous.mul (Real.continuous_cos.comp (continuous_const.mul hfreq_cont))).mul
          hP_cont).aestronglyMeasurable)
      (((gwBump.continuous.mul (Real.continuous_cos.comp (continuous_const.mul hfreq_cont))).mul
        hP_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport
            fun k hk => subset_closure fun h0 => hk (by simp [h0])))
      (((gwBump.continuous.mul (Real.continuous_sin.comp (continuous_const.mul hfreq_cont))).mul
        hfreq_cont |>.mul hP_cont).neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k s _ => by
        rw [Real.norm_eq_abs, abs_neg]
        have heq : gwBump k * Real.sin (s * freq k) * freq k * P k =
            (gwBump k * (freq k) ^ 1 * P k) * Real.sin (s * freq k) := by ring
        rw [heq, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hM₁ k))
      hB₁_int
      (Filter.Eventually.of_forall fun k s _ => by
        have h1 : HasDerivAt (fun r : ℝ => r * freq k) (freq k) s := by
          simpa using (hasDerivAt_id' s).mul_const (freq k)
        have h2 := ((h1.cos).const_mul (gwBump k)).mul_const (P k)
        exact h2.congr_deriv (by ring))
    exact h.2
  have hd2 : HasDerivAt (deriv (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0))
      (∫ k : PauliJordan.Momentum, -(gwBump k * (freq k) ^ 2 * P k)) 0 := by
    have hfun : deriv (fun s : ℝ => boostedVacuumGW (s • Pi.single 0 1) 0 0) =
        fun t => ∫ k : PauliJordan.Momentum, -(gwBump k * Real.sin (t * freq k) * freq k * P k) :=
      funext fun t => (hd1 t).deriv
    rw [hfun]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (x₀ := (0 : ℝ)) (s := Set.univ)
      (F := fun s k => -(gwBump k * Real.sin (s * freq k) * freq k * P k))
      (F' := fun s k => -(gwBump k * Real.cos (s * freq k) * (freq k) ^ 2 * P k))
      (bound := Set.indicator (Metric.closedBall gwCenter 1) (fun _ => M₂))
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s =>
        (((gwBump.continuous.mul (Real.continuous_sin.comp (continuous_const.mul hfreq_cont))).mul
          hfreq_cont).mul hP_cont).neg.aestronglyMeasurable)
      ((((gwBump.continuous.mul (Real.continuous_sin.comp (continuous_const.mul hfreq_cont))).mul
        hfreq_cont).mul hP_cont).neg.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport
            fun k hk => subset_closure fun h0 => hk (by simp [h0])))
      ((((gwBump.continuous.mul (Real.continuous_cos.comp (continuous_const.mul hfreq_cont))).mul
        (hfreq_cont.pow 2)).mul hP_cont).neg.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k s _ => by
        rw [Real.norm_eq_abs, abs_neg]
        have heq : gwBump k * Real.cos (s * freq k) * (freq k) ^ 2 * P k =
            (gwBump k * (freq k) ^ 2 * P k) * Real.cos (s * freq k) := by ring
        rw [heq, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hM₂ k))
      hB₂_int
      (Filter.Eventually.of_forall fun k s _ => by
        have h1 : HasDerivAt (fun r : ℝ => r * freq k) (freq k) s := by
          simpa using (hasDerivAt_id' s).mul_const (freq k)
        have h2 := ((((h1.sin).const_mul (gwBump k)).mul_const (freq k)).mul_const (P k)).neg
        exact h2.congr_deriv (by ring))
    simpa only [zero_mul, Real.cos_zero, mul_one] using h.2
  rw [hpd00_eq, hd2.deriv]
  let g : PauliJordan.Momentum → ℝ := fun k => -(gwBump k * (freq k) ^ 2 * P k)
  have hg_cont : Continuous g := ((gwBump.continuous.mul (hfreq_cont.pow 2)).mul hP_cont).neg
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact gwBump.hasCompactSupport
        fun k hk => subset_closure fun h0 => hk (by simp [g, h0]))
  have hP_neg : ∀ k ∈ Metric.closedBall gwCenter 1, P k < 0 ∧ 0 < freq k := by
    intro k hk
    rw [Metric.mem_closedBall, dist_eq_norm] at hk
    have hk_sq : (k 0 - 2) ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≤ 1 := by
      have h1 : ‖k - gwCenter‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (k - gwCenter)]
      rw [PiLp.norm_sq_eq_of_L2] at h1
      have hg0 : gwCenter 0 = 2 := by simp [gwCenter]
      have hg1 : gwCenter 1 = 0 := by simp [gwCenter]
      have hg2 : gwCenter 2 = 0 := by simp [gwCenter]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        hg0, hg1, hg2, sub_zero] at h1
      linarith
    have hk0 : 1 ≤ k 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
    have hk1 : |k 1| ≤ 1 := by
      have : k 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (k 0 - 2), sq_nonneg (k 2)]
      nlinarith [sq_abs (k 1), abs_nonneg (k 1)]
    have hk2 : |k 2| ≤ 1 := by
      have : k 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (k 0 - 2), sq_nonneg (k 1)]
      nlinarith [sq_abs (k 2), abs_nonneg (k 2)]
    have hP_eq : P k = -(k 0 * ((1 / 2) * k 1 * k 2 + (19 / 8) * (k 0 ^ 2 + k 1 ^ 2))) := by
      simp only [P, quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, gwPolarization,
        gwVecU, gwVecV, Matrix.of_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hP_lt : P k < 0 := by
      rw [hP_eq]
      have h12 : -(1 / 2 : ℝ) ≤ (1 / 2) * k 1 * k 2 := by
        have habs : |k 1 * k 2| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ hk1 (abs_nonneg _) hk2
        linarith [(abs_le.mp habs).1]
      nlinarith [sq_nonneg (k 1)]
    have hfreq_pos : 0 < freq k := by
      have hfreq_eq : freq k = 2 * Real.pi * ((21 / 8) * ‖k‖ - (1 / 2) * k 1 + (19 / 8) * k 2) := by
        simp only [freq, Fin.sum_univ_four, c, gwMomentum4, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hnorm_sq : ‖k‖ ^ 2 = k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hcs : ((1 / 2) * k 1 - (19 / 8) * k 2) ^ 2 ≤ (377 / 64) * (k 1 ^ 2 + k 2 ^ 2) := by
        nlinarith [sq_nonneg ((19 / 8) * k 1 + (1 / 2) * k 2)]
      have hnorm_pos : 0 < ‖k‖ := by
        have h1 : 1 ≤ ‖k‖ ^ 2 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
        nlinarith [norm_nonneg k]
      have hsq_lt : ((1 / 2) * k 1 - (19 / 8) * k 2) ^ 2 < ((21 / 8) * ‖k‖) ^ 2 := by
        nlinarith [sq_nonneg (k 0)]
      have hdiff_pos : 0 < (21 / 8) * ‖k‖ - (1 / 2) * k 1 + (19 / 8) * k 2 := by
        by_contra hle
        push Not at hle
        nlinarith
      rw [hfreq_eq]
      exact mul_pos (by positivity) hdiff_pos
    exact ⟨hP_lt, hfreq_pos⟩
  have hg_nn : ∀ k : PauliJordan.Momentum, 0 ≤ g k := fun k => by
    by_cases hk : k ∈ Metric.closedBall gwCenter 1
    · obtain ⟨hPlt, _⟩ := hP_neg k hk
      have hb_nn : 0 ≤ gwBump k := gwBump.nonneg
      dsimp only [g]
      have hbf : 0 ≤ gwBump k * freq k ^ 2 := mul_nonneg hb_nn (sq_nonneg (freq k))
      nlinarith
    · have hlt : gwBump.rOut < dist k gwCenter := by
        simpa [Metric.mem_closedBall, gwBump] using hk
      have h0 : gwBump k = 0 := gwBump.zero_of_le_dist hlt.le
      simp [g, h0]
  rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
  have hsub : Metric.ball gwCenter (1 / 2) ⊆ Function.support g := by
    intro k hk
    have hk_cl : k ∈ Metric.closedBall gwCenter (1 / 2) := Metric.ball_subset_closedBall hk
    have hk1 : k ∈ Metric.closedBall gwCenter 1 :=
      Metric.closedBall_subset_closedBall (by norm_num) hk_cl
    have hb1 : gwBump k = 1 := gwBump.one_of_mem_closedBall hk_cl
    obtain ⟨hPlt, hfreq_pos⟩ := hP_neg k hk1
    change g k ≠ 0
    dsimp only [g]
    rw [hb1, one_mul]
    nlinarith [sq_pos_of_pos hfreq_pos]
  exact lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos volume ⟨gwCenter, Metric.mem_ball_self (by norm_num)⟩)
    (measure_mono hsub)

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
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, h, hf_ne, _, hT00, hadm, hharm, hG00, _, _, haraki, _⟩ :=
      CoherentEntropyAreaEinsteinEquiv.exists_nonzero_wave_admissible_araki_einstein_witness hm hG
    have hbal : OpenStep_L10_CoherentAreaBalance m hm G h f :=
      ⟨hG, fun g s => (haraki g s).2.2⟩
    have hchain := coherent_balance_end_to_end_chain hm f hadm hbal hharm
    obtain ⟨x₀, hx₀⟩ := hT00
    have hbox_neg : flatDalembertian (fun z => traceReversed h z 0 0) x₀ < 0 := by
      rw [hchain.2.2.1 x₀ 0 0]
      have hc : 0 < 16 * Real.pi * G := by positivity
      nlinarith
    exact ⟨f, h, hf_ne, ⟨x₀, hx₀⟩, hadm, hbal, hharm, hG00, ⟨x₀, hbox_neg⟩⟩
  · obtain ⟨hadm, hharm, _, _, hRiem, _, hS1⟩ :=
      EntropyAreaControls.gravitational_wave_vacuum_zero_both_sides hm hG
    have hbal : OpenStep_L10_CoherentAreaBalance m hm G
        LinearizedEinsteinExistence.localizedVacuumGW 0 := ⟨hG, hS1⟩
    have hchain := coherent_balance_end_to_end_chain hm 0 hadm hbal hharm
    refine ⟨hadm, hbal, hharm, fun x a' b' => ?_, hRiem⟩
    exact hchain.2.2.2.1 x (classicalWaveStressEnergy_zero_eq_zero m hm x) a' b'
  · obtain ⟨hadm, hgauge, hstat, hEin, hlap, _⟩ := smoothedPointMass_properties G M ha
    have hT := smoothedPlummer_conservedDecayingMatter M ha
    have hbal := link2_linearized_einstein_to_stress_balance hG hadm hT hEin
    have hpres : OpenStep_PressurelessSource (smoothedPlummerStress M a) := fun x => by
      simp [smoothedPlummerStress]
    have hpos_ρ : ∀ x : MinkowskiSpace, 0 < smoothedPlummerDensity M a x := fun x => by
      unfold smoothedPlummerDensity
      have hr2 := plummerR2_pos ha x
      unfold plummerR2 at hr2
      have hsr : 0 < Real.sqrt (a ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := Real.sqrt_pos.2 hr2
      positivity
    refine ⟨hadm, hT, hbal, hgauge, hstat, hpres, fun x => ⟨hpos_ρ x, hlap x⟩,
      plummer_radial_mass_integral hM ha, fun x r hr hr2 => ⟨?_, fun i => ?_⟩⟩
    · have hcont : ContinuousAt
          (fun ε : ℝ => -(G * M) / Real.sqrt (ε ^ 2 + r ^ 2)) 0 := by
        have hsum : ContinuousAt (fun ε : ℝ => ε ^ 2 + r ^ 2) 0 :=
          (continuous_id.pow 2).continuousAt.add continuousAt_const
        exact continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp hsum)
          (by simpa [hr.le] using hr.ne')
      have hval : -(G * M) / Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) = -(G * M) / r := by
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hr.le]
      have ht : Tendsto (fun ε : ℝ => -(G * M) / Real.sqrt (ε ^ 2 + r ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M) / r)) := by
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' (Filter.Eventually.of_forall fun ε => ?_)
      simp only [newtonPotential, smoothedPointMassPerturbation, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
      have harg : ε ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = ε ^ 2 + r ^ 2 := by linarith
      rw [harg]
      ring
    · have hcont : ContinuousAt
          (fun ε : ℝ => -(G * M * x i.succ / ((ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + r ^ 2)))) 0 := by
        have hsum : ContinuousAt (fun ε : ℝ => ε ^ 2 + r ^ 2) 0 :=
          (continuous_id.pow 2).continuousAt.add continuousAt_const
        have hden : ContinuousAt
            (fun ε : ℝ => (ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + r ^ 2)) 0 :=
          hsum.mul (Real.continuous_sqrt.continuousAt.comp hsum)
        have hne : ((0 : ℝ) ^ 2 + r ^ 2) * Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) ≠ 0 := by
          rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hr.le]
          exact mul_ne_zero (pow_ne_zero 2 hr.ne') hr.ne'
        exact (continuousAt_const.div hden hne).neg
      have hval : -(G * M * x i.succ /
            (((0 : ℝ) ^ 2 + r ^ 2) * Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2))) =
          -(G * M * x i.succ / r ^ 3) := by
        rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hr.le]
        ring
      have ht : Tendsto
          (fun ε : ℝ => -(G * M * x i.succ / ((ε ^ 2 + r ^ 2) * Real.sqrt (ε ^ 2 + r ^ 2))))
          (𝓝[>] (0 : ℝ)) (𝓝 (-(G * M * x i.succ / r ^ 3))) := by
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpd := (smoothedPointMass_properties G M hε).2.2.2.2.2 x i
      rw [hpd]
      unfold plummerForceTerm
      have harg : ε ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = ε ^ 2 + r ^ 2 := by linarith
      rw [harg]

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
  intro h
  have hp_sm : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : MinkowskiSpace => z i) := fun i =>
    (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
  have hli_eq : (fun z : MinkowskiSpace => lorentzInner z z) =
      fun z => -(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    funext z; rw [lorentzInner_apply]; ring
  have hli_sm : ContDiff ℝ ∞ (fun z : MinkowskiSpace => lorentzInner z z) := by
    rw [hli_eq]
    exact ((((hp_sm 0).pow 2).neg.add ((hp_sm 1).pow 2)).add ((hp_sm 2).pow 2)).add
      ((hp_sm 3).pow 2)
  have hsm : Smooth Set.univ h := by
    intro a b
    have heq : (fun z : MinkowskiSpace => h z a b) = fun z =>
        (if a = b then -2 * lorentzInner z z * staticQuadDiagWeight a else 0) +
          (minkowskiMat (d := 4) a a * z a) * (staticQuadDiagWeight b * z b) +
          (minkowskiMat (d := 4) b b * z b) * (staticQuadDiagWeight a * z a) := rfl
    rw [heq]
    have h1 : ContDiff ℝ ∞ (fun z : MinkowskiSpace =>
        if a = b then -2 * lorentzInner z z * staticQuadDiagWeight a else 0) := by
      split_ifs
      · exact (contDiff_const.mul hli_sm).mul contDiff_const
      · exact contDiff_const
    exact ((h1.add ((contDiff_const.mul (hp_sm a)).mul (contDiff_const.mul (hp_sm b)))).add
      ((contDiff_const.mul (hp_sm b)).mul (contDiff_const.mul (hp_sm a)))).contDiffOn
  have hsymm : ∀ x : MinkowskiSpace, (h x)ᵀ = h x := fun x => by
    ext a b
    simp only [Matrix.transpose_apply, h, staticQuadNonDecayPerturbation, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; ring
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]; ring
  have hh00 : (fun z : MinkowskiSpace => h z 0 0) =
      fun z => -6 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by
    funext z
    simp only [h, staticQuadNonDecayPerturbation, Matrix.of_apply, ↓reduceIte,
      staticQuadDiagWeight, minkowskiMat, minkowskiDiag, lorentzInner_apply]
    ring
  have hnot_adm : ¬ OpenStep_L07_AdmissiblePerturbation h := by
    intro hadm
    obtain ⟨C, hC⟩ := hadm.plane_deriv_decay 1 0
    have hpd2 : ∀ x : MinkowskiSpace, pd 2 (fun z => h z 0 0) x = -12 * x 2 := fun x => by
      rw [hh00]
      have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) x
      have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) x
      have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) x
      rw [pd_const_mul (-6) ((hd1.fun_add hd2).fun_add hd3) 2,
        pd_add (hd1.fun_add hd2) hd3 2, pd_add hd1 hd2 2,
        pd_coord_sq, pd_coord_sq, pd_coord_sq]
      simp
      ring
    let n : ℕ := Nat.ceil |C| + 1
    let y : Fin 2 → ℝ := ![(n : ℝ), 0]
    have hpt : LinearizedAreaIdentity.poincareEdgeParam 1 0 y = ![0, 0, (n : ℝ), 0] := by
      ext i
      change (lorentzAction (sl2c_to_lorentz 1) (LinearizedAreaIdentity.stdEdgeParam 0 y) + 0) i = _
      fin_cases i <;>
        simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val,
          LinearizedAreaIdentity.stdEdgeParam, y]
    have hb := (hC y 0 0 2 0).1
    rw [hpt, hpd2] at hb
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnorm_y : ‖y‖ = (n : ℝ) := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hn_pos.le]
        intro i
        fin_cases i
        · simp [y]
        · simp [y, hn_pos.le]
      · have h0 := norm_le_pi_norm y 0
        simpa [y, Real.norm_eq_abs, abs_of_pos hn_pos] using h0
    rw [hnorm_y, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos hn_pos, le_div_iff₀ (by positivity)] at hb
    have hC_lt : |C| < (n : ℝ) := by
      dsimp only [n]
      have h1 := Nat.le_ceil |C|
      push_cast
      linarith
    have hCle : C ≤ |C| := le_abs_self C
    have h1 : 1 ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hderiv2_zero : ∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      deriv (deriv (fun τ : ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s = 0 := by
    intro g s y
    let Λ := sl2c_to_lorentz g.2
    let k : MinkowskiSpace := Λ.val *ᵥ LinearizedAreaIdentity.stdNullVec
    let e₂ : MinkowskiSpace := Λ.val *ᵥ Pi.single 2 1
    let e₃ : MinkowskiSpace := Λ.val *ᵥ Pi.single 3 1
    let p₀ : MinkowskiSpace := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam 0 y + g.1
    have hlor : ∀ u v : MinkowskiSpace,
        lorentzInner (Λ.val *ᵥ u) (Λ.val *ᵥ v) = lorentzInner u v := by
      intro u v
      rw [← PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner,
        ← PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner,
        PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric,
        ← quad_congr Λ.val, Λ.property.1]
    have hkk : lorentzInner k k = 0 := by
      rw [hlor, lorentzInner_apply]; simp [LinearizedAreaIdentity.stdNullVec]
    have hke₂ : lorentzInner k e₂ = 0 := by
      rw [hlor, lorentzInner_apply]; simp [LinearizedAreaIdentity.stdNullVec]
    have hke₃ : lorentzInner k e₃ = 0 := by
      rw [hlor, lorentzInner_apply]; simp [LinearizedAreaIdentity.stdNullVec]
    have hpt : ∀ τ : ℝ, Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam τ y + g.1 = p₀ + τ • k := by
      intro τ
      have hstd : LinearizedAreaIdentity.stdEdgeParam τ y =
          LinearizedAreaIdentity.stdEdgeParam 0 y + τ • LinearizedAreaIdentity.stdNullVec := by
        ext i
        fin_cases i <;>
          simp [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec]
      rw [hstd, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [p₀, k]
      abel
    have hquad_affine : ∀ (v : MinkowskiSpace), lorentzInner k v = 0 →
        ∃ c₀ c₁ : ℝ, ∀ τ : ℝ, quad (h (p₀ + τ • k)) v v = c₀ + c₁ * τ := by
      intro v hkv
      have hli_τ : ∀ τ : ℝ, lorentzInner (p₀ + τ • k) (p₀ + τ • k) =
          lorentzInner p₀ p₀ + 2 * lorentzInner p₀ k * τ := fun τ => by
        have hexp : lorentzInner (p₀ + τ • k) (p₀ + τ • k) =
            lorentzInner p₀ p₀ + 2 * τ * lorentzInner p₀ k + τ ^ 2 * lorentzInner k k := by
          simp only [lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hexp, hkk]
        ring
      have hliv_τ : ∀ τ : ℝ, lorentzInner (p₀ + τ • k) v = lorentzInner p₀ v := fun τ => by
        have hexp : lorentzInner (p₀ + τ • k) v = lorentzInner p₀ v + τ * lorentzInner k v := by
          simp only [lorentzInner_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hexp, hkv, mul_zero, add_zero]
      have hq_exp : ∀ x : MinkowskiSpace, quad (h x) v v =
          -2 * lorentzInner x x * (∑ a : Fin 4, staticQuadDiagWeight a * v a ^ 2) +
            2 * lorentzInner x v * (∑ a : Fin 4, staticQuadDiagWeight a * x a * v a) := by
        intro x
        simp only [quad, dotProduct, Matrix.mulVec, h, staticQuadNonDecayPerturbation,
          Matrix.of_apply, lorentzInner_apply, Fin.sum_univ_four, minkowskiMat, minkowskiDiag,
          ↓reduceIte, Fin.reduceEq]
        ring
      refine ⟨-2 * lorentzInner p₀ p₀ * (∑ a : Fin 4, staticQuadDiagWeight a * v a ^ 2) +
            2 * lorentzInner p₀ v * (∑ a : Fin 4, staticQuadDiagWeight a * p₀ a * v a),
          -4 * lorentzInner p₀ k * (∑ a : Fin 4, staticQuadDiagWeight a * v a ^ 2) +
            2 * lorentzInner p₀ v * (∑ a : Fin 4, staticQuadDiagWeight a * k a * v a),
          fun τ => ?_⟩
      rw [hq_exp, hli_τ, hliv_τ]
      have hsum : ∑ a : Fin 4, staticQuadDiagWeight a * (p₀ + τ • k) a * v a =
          (∑ a : Fin 4, staticQuadDiagWeight a * p₀ a * v a) +
            τ * (∑ a : Fin 4, staticQuadDiagWeight a * k a * v a) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum]
      ring
    have hpb_eq : ∀ (j : Fin 4) (τ : ℝ),
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) j j =
          quad (h (p₀ + τ • k)) (Λ.val *ᵥ Pi.single j 1) (Λ.val *ᵥ Pi.single j 1) := by
      intro j τ
      change ((Λ.valᵀ * h (Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam τ y + g.1) * Λ.val) j j) = _
      rw [hpt τ, ← quad_congr Λ.val]
      simp [quad, dotProduct, Matrix.mulVec, Pi.single_apply]
    obtain ⟨c₀, c₁, hc⟩ := hquad_affine e₂ hke₂
    obtain ⟨d₀, d₁, hd⟩ := hquad_affine e₃ hke₃
    have hfun : (fun τ : ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) =
        fun τ => (c₀ + d₀) + (c₁ + d₁) * τ := by
      funext τ
      rw [hpb_eq 2 τ, hpb_eq 3 τ, hc τ, hd τ]
      ring
    have hd1 : deriv (fun τ : ℝ => (c₀ + d₀) + (c₁ + d₁) * τ) = fun _ => c₁ + d₁ := by
      funext τ
      have h1 : HasDerivAt (fun t : ℝ => (c₀ + d₀) + (c₁ + d₁) * t) (c₁ + d₁) τ := by
        simpa using (hasDerivAt_const τ (c₀ + d₀)).fun_add ((hasDerivAt_id τ).const_mul (c₁ + d₁))
      exact h1.deriv
    rw [hfun, hd1, deriv_const]
  have harea0 : ∀ (g : PoincareCover) (s : ℝ), LinearizedAreaIdentity.areaAccel h g s = 0 := by
    intro g s
    unfold LinearizedAreaIdentity.areaAccel
    have h0 : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ =>
          LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s) = fun _ => 0 :=
      funext (hderiv2_zero g s)
    rw [h0, integral_zero, mul_zero]
  have hbal_coh : OpenStep_L10_CoherentAreaBalance m hm G h 0 :=
    ⟨hG, fun g s => by rw [wedgeArakiEntropy_zero_deriv2_eq_zero, harea0]; simp⟩
  have hbal_str : OpenStep_L10_StressAreaBalance G h 0 := by
    refine ⟨hG, fun g s => ?_⟩
    have h0 : (fun y : Fin 2 → ℝ =>
        quad ((0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext _; simp [quad]
    rw [h0, integral_zero, mul_zero, harea0, zero_div, add_zero]
  have htr_eq : metricTraceFlat h =
      fun z => 6 * z 0 ^ 2 + 2 * z 1 ^ 2 + 2 * z 2 ^ 2 + 2 * z 3 ^ 2 := by
    funext z
    rw [metricTraceFlat_eq_diag]
    simp only [Fin.sum_univ_four, h, staticQuadNonDecayPerturbation, Matrix.of_apply,
      staticQuadDiagWeight, minkowskiMat, minkowskiDiag, lorentzInner_apply, ↓reduceIte,
      Fin.reduceEq]
    ring
  have hpd_tr : ∀ (d : Fin 4) (x : MinkowskiSpace),
      pd d (metricTraceFlat h) x = if d = 0 then 12 * x 0 else 4 * x d := by
    intro d x
    rw [htr_eq]
    have hd0 := ((hp_sm 0).pow 2).differentiable (by simp) x
    have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) x
    have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) x
    have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) x
    rw [pd_add ((hd0.const_mul 6).fun_add (hd1.const_mul 2) |>.fun_add (hd2.const_mul 2))
        (hd3.const_mul 2) d,
      pd_add ((hd0.const_mul 6).fun_add (hd1.const_mul 2)) (hd2.const_mul 2) d,
      pd_add (hd0.const_mul 6) (hd1.const_mul 2) d,
      pd_const_mul 6 hd0 d, pd_const_mul 2 hd1 d, pd_const_mul 2 hd2 d, pd_const_mul 2 hd3 d,
      pd_coord_sq, pd_coord_sq, pd_coord_sq, pd_coord_sq]
    fin_cases d <;> simp <;> ring
  have hpd_h : ∀ (a b c : Fin 4) (x : MinkowskiSpace),
      pd c (fun z => h z a b) x =
        (if a = b then -4 * staticQuadDiagWeight a * minkowskiMat (d := 4) c c * x c else 0) +
        (minkowskiMat (d := 4) a a * staticQuadDiagWeight b +
          minkowskiMat (d := 4) b b * staticQuadDiagWeight a) *
          ((if a = c then x b else 0) + (if b = c then x a else 0)) := by
    intro a b c x
    have hfun : (fun z => h z a b) = fun z =>
        (if a = b then -2 * staticQuadDiagWeight a *
            (-(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) else 0) +
          (minkowskiMat (d := 4) a a * staticQuadDiagWeight b +
            minkowskiMat (d := 4) b b * staticQuadDiagWeight a) * (z a * z b) := by
      funext z
      simp only [h, staticQuadNonDecayPerturbation, Matrix.of_apply, lorentzInner_apply]
      split_ifs <;> ring
    have hdli : DifferentiableAt ℝ
        (fun z : MinkowskiSpace => -(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) x :=
      (((((hp_sm 0).pow 2).neg.add ((hp_sm 1).pow 2)).add ((hp_sm 2).pow 2)).add
        ((hp_sm 3).pow 2)).differentiable (by simp) x
    have hdab : DifferentiableAt ℝ (fun z : MinkowskiSpace => z a * z b) x :=
      ((hp_sm a).mul (hp_sm b)).differentiable (by simp) x
    have hpd_li : pd c (fun z : MinkowskiSpace => -(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) x =
        2 * minkowskiMat (d := 4) c c * x c := by
      have hd0 := ((hp_sm 0).pow 2).differentiable (by simp) x
      have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) x
      have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) x
      have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) x
      have hd0n : DifferentiableAt ℝ (fun z : MinkowskiSpace => -(z 0 ^ 2)) x := hd0.fun_neg
      rw [pd_add ((hd0n.fun_add hd1).fun_add hd2) hd3 c,
        pd_add (hd0n.fun_add hd1) hd2 c, pd_add hd0n hd1 c,
        show pd c (fun z : MinkowskiSpace => -(z 0 ^ 2)) x = -pd c (fun z => z 0 ^ 2) x by
          have hneg : (fun z : MinkowskiSpace => -(z 0 ^ 2)) = fun z => (-1 : ℝ) * z 0 ^ 2 := by
            funext z; ring
          rw [hneg, pd_const_mul (-1 : ℝ) hd0 c]; ring,
        pd_coord_sq, pd_coord_sq, pd_coord_sq, pd_coord_sq]
      fin_cases c <;> simp [minkowskiMat, minkowskiDiag]
    rw [hfun]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have hdab' : DifferentiableAt ℝ (fun z : MinkowskiSpace => z a * z a) x := hdab
      rw [pd_add (hdli.const_mul (-2 * staticQuadDiagWeight a))
          (hdab'.const_mul (minkowskiMat (d := 4) a a * staticQuadDiagWeight a +
            minkowskiMat (d := 4) a a * staticQuadDiagWeight a)) c,
        pd_const_mul _ hdli c, pd_const_mul _ hdab' c, hpd_li, pd_coord_mul]
      ring
    · simp only [hab, ↓reduceIte, zero_add]
      rw [pd_const_mul _ hdab c, pd_coord_mul]
  have hgauge : OpenStep_HarmonicGauge h := by
    intro x d
    rw [lorenzDiv_eq_h_sub_trace isOpen_univ hsm (mem_univ x) d, hpd_tr d x]
    simp only [Fin.sum_univ_four, hpd_h]
    fin_cases d <;>
      simp [minkowskiMat, minkowskiDiag, staticQuadDiagWeight] <;> ring
  have hnewt : newtonPotential h = fun z => 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 := by
    funext z
    unfold newtonPotential
    rw [show h z 0 0 = -6 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) from congrFun hh00 z]
    ring
  have hpd_newt : ∀ (c : Fin 4) (x : MinkowskiSpace),
      pd c (newtonPotential h) x = if c = 0 then 0 else 6 * x c := by
    intro c x
    rw [hnewt]
    have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) x
    have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) x
    have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) x
    rw [pd_add ((hd1.const_mul 3).fun_add (hd2.const_mul 3)) (hd3.const_mul 3) c,
      pd_add (hd1.const_mul 3) (hd2.const_mul 3) c,
      pd_const_mul 3 hd1 c, pd_const_mul 3 hd2 c, pd_const_mul 3 hd3 c,
      pd_coord_sq, pd_coord_sq, pd_coord_sq]
    fin_cases c <;> simp <;> ring
  have hstat : OpenStep_QuasiStaticPotential h := fun x => by
    have h0 : pd 0 (newtonPotential h) = fun _ => 0 := funext fun z => by rw [hpd_newt 0 z]; simp
    rw [h0, pd_const]
  have hlap0 : spatialLaplacian (newtonPotential h) 0 = 18 := by
    unfold spatialLaplacian
    rw [Fin.sum_univ_three]
    have hpd2 : ∀ i : Fin 3, pd i.succ (pd i.succ (newtonPotential h)) 0 = 6 := fun i => by
      have h1 : pd i.succ (newtonPotential h) = fun z => 6 * z i.succ := funext fun z => by
        rw [hpd_newt i.succ z]; simp [Fin.succ_ne_zero i]
      rw [h1, pd_const_mul 6 ((hp_sm i.succ).differentiable (by simp) 0) i.succ, pd_coord]
      simp
    simp only [hpd2]
    norm_num
  have hbar00 : (fun z => traceReversed h z 0 0) =
      fun z => 3 * z 0 ^ 2 - 5 * z 1 ^ 2 - 5 * z 2 ^ 2 - 5 * z 3 ^ 2 := by
    funext z
    unfold traceReversed
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
      minkowskiDiag, ↓reduceIte]
    rw [show h z 0 0 = -6 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) from congrFun hh00 z,
      congrFun htr_eq z]
    ring
  have hbox0 : flatDalembertian (fun z => traceReversed h z 0 0) 0 = -36 := by
    have hpd1 : ∀ c : Fin 4, pd c (fun z => traceReversed h z 0 0) =
        fun z => if c = 0 then 6 * z 0 else -10 * z c := fun c => by
      funext z
      rw [hbar00]
      have hd0 := ((hp_sm 0).pow 2).differentiable (by simp) z
      have hd1 := ((hp_sm 1).pow 2).differentiable (by simp) z
      have hd2 := ((hp_sm 2).pow 2).differentiable (by simp) z
      have hd3 := ((hp_sm 3).pow 2).differentiable (by simp) z
      rw [pd_sub (((hd0.const_mul 3).fun_sub (hd1.const_mul 5)).fun_sub (hd2.const_mul 5))
          (hd3.const_mul 5) c,
        pd_sub ((hd0.const_mul 3).fun_sub (hd1.const_mul 5)) (hd2.const_mul 5) c,
        pd_sub (hd0.const_mul 3) (hd1.const_mul 5) c,
        pd_const_mul 3 hd0 c, pd_const_mul 5 hd1 c, pd_const_mul 5 hd2 c, pd_const_mul 5 hd3 c,
        pd_coord_sq, pd_coord_sq, pd_coord_sq, pd_coord_sq]
      fin_cases c <;> simp <;> ring
    have hpd2 : ∀ c : Fin 4, pd c (pd c (fun z => traceReversed h z 0 0)) 0 =
        if c = 0 then 6 else -10 := fun c => by
      rw [hpd1 c]
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte]
        rw [pd_const_mul 6 ((hp_sm 0).differentiable (by simp) 0) 0, pd_coord]
        simp
      · simp only [hc, ↓reduceIte]
        rw [pd_const_mul (-10) ((hp_sm c).differentiable (by simp) 0) c, pd_coord]
        simp
    unfold flatDalembertian
    simp only [Fin.sum_univ_four, hpd2, minkowskiMat, Matrix.of_apply, minkowskiDiag,
      ↓reduceIte, Fin.reduceEq]
    norm_num
  have hEin0 : linEinstein h 0 0 0 = 18 := by
    have hpd0 : ∀ c μ : Fin 4, pd c (lorenzDiv h μ) 0 = 0 := fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ 0) c, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hsm (fun y _ => hsymm y)
      (mem_univ 0) 0 0
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlin
    rw [hlin, hbox0]
    norm_num
  refine ⟨hnot_adm, openStep_conservedDecayingMatter_zero, hderiv2_zero, hbal_coh, hbal_str,
    hgauge, hstat, openStep_pressurelessSource_zero, ?_, ?_, ?_⟩
  · rw [hEin0, classicalWaveStressEnergy_zero_eq_zero]
    norm_num
  · rw [hbox0]; norm_num
  · rw [hlap0]; norm_num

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
  intro h
  obtain ⟨f, _, _, hadm, _, hR, hL, hexR, hexL, hneE⟩ :=
    EntropyAreaControls.uncut_waves_araki_entropy_flat_ambiguity hm hG
  have hgauge : OpenStep_HarmonicGauge h := fun x d => by
    have htr0 : traceReversed h = 0 := by
      ext z a b
      simp [h, traceReversed, metricTraceFlat]
    unfold lorenzDiv
    simp [htr0, pd_const]
  have hnot_bal : ¬ OpenStep_L10_CoherentAreaBalance m hm G h f := by
    intro hbal
    have hEin := (coherent_balance_end_to_end_chain hm f hadm hbal hgauge).1
    obtain ⟨x, a, b, hne⟩ := hneE
    exact hne (hEin x a b)
  exact ⟨f, hadm, hgauge, fun g b hsub s hs => (hR g b hsub).choose_spec.2.2 s hs,
    fun g b hsub s hs => (hL g b hsub).2 s hs, hexR, hexL, hnot_bal, hneE⟩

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
  intro h
  have heq : h = smoothedPointMassPerturbation 1 1 1 := by
    funext x
    simp [h, LinearizedAreaIdentity.smoothedNewtonianPerturbation, smoothedPointMassPerturbation]
  obtain ⟨hadm, hgauge, hstat, hEin1, hlap1, _⟩ := smoothedPointMass_properties 1 1 one_pos
  rw [← heq] at hadm hgauge hstat hEin1 hlap1
  have hEin00 : linEinstein h 0 0 0 = 6 := by
    rw [hEin1 0 0 0]
    simp only [smoothedPlummerStress, Matrix.of_apply, smoothedPlummerDensity, Pi.zero_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num
    field_simp [hpi]
    ring
  have hlap0 : spatialLaplacian (newtonPotential h) 0 = 3 := by
    rw [hlap1 0]
    simp only [smoothedPlummerDensity, Pi.zero_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hbox0 : flatDalembertian (fun z => traceReversed h z 0 0) 0 = -12 := by
    have hpd0 : ∀ c μ : Fin 4, pd c (lorenzDiv h μ) 0 = 0 := fun c μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ 0) c, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hadm.smooth
      (fun y _ => hadm.symm y) (mem_univ 0) 0 0
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlin
    linarith
  have hnot_str : ¬ OpenStep_L10_StressAreaBalance G h 0 := by
    intro hbal
    have hE := (stress_balance_iff_linearized_einstein hG hadm
      openStep_conservedDecayingMatter_zero).mp hbal 0 0 0
    simp only [Pi.zero_apply, Matrix.zero_apply, mul_zero] at hE
    linarith
  have hnot_coh : ¬ OpenStep_L10_CoherentAreaBalance m hm G h 0 := by
    intro hbal
    have hE := (coherent_balance_end_to_end_chain hm 0 hadm hbal hgauge).1 0 0 0
    rw [classicalWaveStressEnergy_zero_eq_zero] at hE
    simp only [Matrix.zero_apply, mul_zero] at hE
    linarith
  refine ⟨hadm, openStep_conservedDecayingMatter_zero, hnot_coh, hnot_str, hgauge, hstat,
    openStep_pressurelessSource_zero, ?_, ?_, ?_⟩
  · rw [hEin00, classicalWaveStressEnergy_zero_eq_zero]
    norm_num
  · rw [hbox0]; norm_num
  · rw [hlap0]; norm_num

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
  obtain ⟨f, h₀, hf_ne, _, ⟨x₀, hx₀⟩, hadm₀, hharm₀, _, _, hEin₀, _, _⟩ :=
    CoherentEntropyAreaEinsteinEquiv.exists_nonzero_wave_admissible_araki_einstein_witness hm hG
  let r : ℝ := c / (8 * Real.pi * G)
  let h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => r • h₀ x
  have h8piG_ne : 8 * Real.pi * G ≠ 0 := by positivity
  have hadm : OpenStep_L07_AdmissiblePerturbation h := admissible_smul r hadm₀
  have hgauge : OpenStep_HarmonicGauge h := fun x d => by
    rw [lorenzDiv_smul r hadm₀.smooth d x, hharm₀ x d, mul_zero]
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b := fun x a b => by
    rw [linEinstein_smul r hadm₀.smooth a b x, hEin₀ x a b]
    dsimp only [r]
    field_simp [h8piG_ne]
  have hEin_ne : linEinstein h 0 0 x₀ ≠
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ 0 0 := by
    rw [hEin x₀ 0 0]
    intro heq
    exact hc (mul_right_cancel₀ hx₀.ne' heq)
  have hbox_ne : flatDalembertian (fun z => traceReversed h z 0 0) x₀ ≠
      -(16 * Real.pi * G) *
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ 0 0 := by
    have hpd0 : ∀ e μ : Fin 4, pd e (lorenzDiv h μ) x₀ = 0 := fun e μ => by
      rw [pd_congr isOpen_univ (fun y _ => hgauge y μ) (mem_univ x₀) e, pd_const]
    have hlin := linEinstein_eq_dalembertian_add_lorenz isOpen_univ hadm.smooth
      (fun y _ => hadm.symm y) (mem_univ x₀) 0 0
    simp only [hpd0, add_zero, mul_zero, Finset.sum_const_zero, sub_zero] at hlin
    intro heq
    apply hEin_ne
    linarith
  have hnot_bal : ¬ OpenStep_L10_CoherentAreaBalance m hm G h f := by
    intro hbal
    exact hEin_ne ((coherent_balance_end_to_end_chain hm f hadm hbal hgauge).1 x₀ 0 0)
  exact ⟨f, h, hf_ne, hadm, hnot_bal, hgauge, hEin, ⟨x₀, hEin_ne, hbox_ne⟩⟩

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
  intro h
  have hp_sm : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : MinkowskiSpace => x i) := fun i =>
    (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
  have hξ_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => staticGaussianNonHarmonicGauge x a) := fun a => by
    by_cases ha : a = 0
    · subst ha
      have heq : (fun x => staticGaussianNonHarmonicGauge x 0) =
          fun x => x 0 * staticGaussianPot x := funext fun x => by
        simp [staticGaussianNonHarmonicGauge]
      rw [heq]; exact (hp_sm 0).mul contDiff_staticGaussianPot
    · have heq : (fun x => staticGaussianNonHarmonicGauge x a) = fun _ => 0 := funext fun x => by
        simp [staticGaussianNonHarmonicGauge, Pi.single_eq_of_ne ha]
      rw [heq]; exact contDiff_const
  have hh_entry : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      h x a b =
        (if a = 0 ∧ b = 0 then 2 else 0) * staticGaussianPot x +
        (if a = 0 ∧ b ≠ 0 then -2 * x 0 * x b else 0) * staticGaussianPot x +
        (if b = 0 ∧ a ≠ 0 then -2 * x 0 * x a else 0) * staticGaussianPot x := by
    intro x a b
    have hpdξ : ∀ c : Fin 4, pd c (fun z => z 0 * staticGaussianPot z) x =
        (if c = 0 then 1 else -2 * x 0 * x c) * staticGaussianPot x := fun c => by
      rw [pd_mul ((hp_sm 0).differentiable (by simp) x)
          (contDiff_staticGaussianPot.differentiable (by simp) x),
        pd_coord, pd_staticGaussianPot]
      by_cases hc : c = 0
      · subst hc; simp
      · have h0c : (0 : Fin 4) ≠ c := Ne.symm hc
        simp [hc, h0c]; ring
    have hpd0 : ∀ (u v : Fin 4), v ≠ 0 →
        pd u (fun z => staticGaussianNonHarmonicGauge z v) x = 0 := fun u v hv => by
      have : (fun z => staticGaussianNonHarmonicGauge z v) = fun _ => 0 := funext fun z => by
        simp [staticGaussianNonHarmonicGauge, Pi.single_eq_of_ne hv]
      rw [this, pd_const]
    have hpd_s0 : ∀ u : Fin 4,
        pd u (fun z => staticGaussianNonHarmonicGauge z 0) x =
          (if u = 0 then 1 else -2 * x 0 * x u) * staticGaussianPot x := fun u => by
      have : (fun z => staticGaussianNonHarmonicGauge z 0) = fun z => z 0 * staticGaussianPot z :=
        funext fun z => by simp [staticGaussianNonHarmonicGauge]
      rw [this, hpdξ]
    unfold h LinearizedAreaIdentity.pureGauge
    simp only [Matrix.of_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha; subst hb; rw [hpd_s0 0]; simp; ring
    · subst ha; rw [hpd0 0 b hb, hpd_s0 b]; simp [hb]
    · subst hb; rw [hpd_s0 a, hpd0 0 a ha]; simp [ha]
    · rw [hpd0 a b hb, hpd0 b a ha]; simp [ha, hb]
  have hh_sm : Smooth Set.univ h := fun a b => by
    have hfun : (fun x => h x a b) = fun x =>
        (if a = 0 ∧ b = 0 then 2 else 0) * staticGaussianPot x +
        (if a = 0 ∧ b ≠ 0 then -2 * x 0 * x b else 0) * staticGaussianPot x +
        (if b = 0 ∧ a ≠ 0 then -2 * x 0 * x a else 0) * staticGaussianPot x :=
      funext fun x => hh_entry x a b
    rw [hfun]
    have h1 : ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
        (if a = 0 ∧ b = 0 then (2 : ℝ) else 0) * staticGaussianPot x) :=
      contDiff_const.mul contDiff_staticGaussianPot
    have h2 : ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
        (if a = 0 ∧ b ≠ 0 then -2 * x 0 * x b else 0) * staticGaussianPot x) := by
      split_ifs
      · exact ((contDiff_const.mul (hp_sm 0)).mul (hp_sm b)).mul contDiff_staticGaussianPot
      · exact contDiff_const.mul contDiff_staticGaussianPot
    have h3 : ContDiff ℝ ∞ (fun x : MinkowskiSpace =>
        (if b = 0 ∧ a ≠ 0 then -2 * x 0 * x a else 0) * staticGaussianPot x) := by
      split_ifs
      · exact ((contDiff_const.mul (hp_sm 0)).mul (hp_sm a)).mul contDiff_staticGaussianPot
      · exact contDiff_const.mul contDiff_staticGaussianPot
    exact ((h1.add h2).add h3).contDiffOn
  have hh_symm : ∀ x, (h x)ᵀ = h x := fun x => by
    ext a b; simp [h, LinearizedAreaIdentity.pureGauge, add_comm]
  have hric0 : ∀ (x : MinkowskiSpace) (a b : Fin 4), linRicci h a b x = 0 := fun x a b =>
    LinearizedAreaIdentity.linRicci_pureGauge_eq_zero hξ_sm a b x
  have hEin0 : ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0 := fun x a b => by
    unfold linEinstein linScalarCurvature
    simp [hric0]
  have hadm : OpenStep_L07_AdmissiblePerturbation h := by
    have hpd_poly : ∀ (x : MinkowskiSpace) (a b c d : Fin 4),
        |pd c (fun z => h z a b) x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x ∧
        |pd c (pd d (fun z => h z a b)) x| ≤
          64 * (1 + |x 0| + |x 1| + |x 2| + |x 3|) ^ 4 * staticGaussianPot x := by
      intro x a b c d
      let S : ℝ := 1 + |x 0| + |x 1| + |x 2| + |x 3|
      have hS1 : 1 ≤ S := by
        dsimp only [S]
        linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hxi : ∀ i : Fin 4, |x i| ≤ S := fun i => by
        dsimp only [S]
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
      have hS4_1 : 1 ≤ S ^ 4 := by
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ zero_le_one hS1 4
      have hS4_2 : S ≤ S ^ 4 := (pow_one S).symm.trans_le (pow_le_pow_right₀ hS1 (by decide : 1 ≤ 4))
      have hS4_3 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 2 ≤ 4)
      have hS4_4 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by decide : 3 ≤ 4)
      have hgp := staticGaussianPot_pos x
      have hterm_0j : ∀ (j : Fin 4),
          |pd c (fun z => -2 * (z 0 * z j * staticGaussianPot z)) x| ≤
            64 * S ^ 4 * staticGaussianPot x ∧
          |pd c (pd d (fun z => -2 * (z 0 * z j * staticGaussianPot z))) x| ≤
            64 * S ^ 4 * staticGaussianPot x := by
        intro j
        have hpd1_fn : ∀ u : Fin 4, pd u (fun z => -2 * (z 0 * z j * staticGaussianPot z)) =
            fun z => (-2 * (if (0 : Fin 4) = u then z j else 0) +
              -2 * (if j = u then z 0 else 0) +
              (if u = 0 then 0 else 4 * z u * (z 0 * z j))) * staticGaussianPot z := by
          intro u; funext z
          have hdm := (((hp_sm 0).mul (hp_sm j)).mul contDiff_staticGaussianPot).differentiable
            (by simp) z
          rw [pd_const_mul (-2) hdm u,
            pd_mul (((hp_sm 0).mul (hp_sm j)).differentiable (by simp) z)
              (contDiff_staticGaussianPot.differentiable (by simp) z),
            pd_coord_mul, pd_staticGaussianPot]
          split_ifs <;> ring
        constructor
        · rw [hpd1_fn c, abs_mul, abs_of_pos hgp]
          have t1 : |-2 * (if (0 : Fin 4) = c then x j else 0)| ≤ 2 * S := by
            split_ifs <;> simp [abs_mul, hxi, zero_le_one.trans hS1]
          have t2 : |-2 * (if j = c then x 0 else 0)| ≤ 2 * S := by
            split_ifs <;> simp [abs_mul, hxi, zero_le_one.trans hS1]
          have t3 : |if c = 0 then 0 else 4 * x c * (x 0 * x j)| ≤ 4 * S ^ 3 := by
            split_ifs
            · simp; positivity
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hm : |x c| * |x 0| * |x j| ≤ S ^ 3 := by
                calc |x c| * |x 0| * |x j| ≤ S * S * S :=
                      mul_le_mul (mul_le_mul (hxi c) (hxi 0) (abs_nonneg _) (by positivity))
                        (hxi j) (abs_nonneg _) (by positivity)
                  _ = S ^ 3 := by ring
              linarith
          have htri : |-2 * (if (0 : Fin 4) = c then x j else 0) +
              -2 * (if j = c then x 0 else 0) +
              (if c = 0 then 0 else 4 * x c * (x 0 * x j))| ≤ 64 * S ^ 4 := by
            have ha := abs_add_le
              (-2 * (if (0 : Fin 4) = c then x j else 0) + -2 * (if j = c then x 0 else 0))
              (if c = 0 then 0 else 4 * x c * (x 0 * x j))
            have hb := abs_add_le
              (-2 * (if (0 : Fin 4) = c then x j else 0))
              (-2 * (if j = c then x 0 else 0))
            linarith
          exact mul_le_mul_of_nonneg_right htri hgp.le
        · let Q : MinkowskiSpace → ℝ := fun z =>
            -2 * (if (0 : Fin 4) = d then z j else 0) + -2 * (if j = d then z 0 else 0) +
              (if d = 0 then 0 else 4 * z d * (z 0 * z j))
          have hQ_d : DifferentiableAt ℝ Q x := by
            have d1 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                -2 * (if (0 : Fin 4) = d then z j else 0)) x := by
              split_ifs; exact ((hp_sm j).differentiable (by simp) x).const_mul (-2)
              exact differentiableAt_const ((-2 : ℝ) * 0)
            have d2 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                -2 * (if j = d then z 0 else 0)) x := by
              split_ifs; exact ((hp_sm 0).differentiable (by simp) x).const_mul (-2)
              exact differentiableAt_const ((-2 : ℝ) * 0)
            have d3 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                if d = 0 then 0 else 4 * z d * (z 0 * z j)) x := by
              split_ifs; exact differentiableAt_const (0 : ℝ)
              exact (((hp_sm d).differentiable (by simp) x).const_mul 4).fun_mul
                (((hp_sm 0).mul (hp_sm j)).differentiable (by simp) x)
            exact (d1.fun_add d2).fun_add d3
          rw [hpd1_fn d, pd_mul hQ_d (contDiff_staticGaussianPot.differentiable (by simp) x) c,
            pd_staticGaussianPot]
          have hQ_bd : |Q x| ≤ 8 * S ^ 3 := by
            dsimp only [Q]
            have t1 : |-2 * (if (0 : Fin 4) = d then x j else 0)| ≤ 2 * S := by
              split_ifs <;> simp [abs_mul, hxi, zero_le_one.trans hS1]
            have t2 : |-2 * (if j = d then x 0 else 0)| ≤ 2 * S := by
              split_ifs <;> simp [abs_mul, hxi, zero_le_one.trans hS1]
            have t3 : |if d = 0 then 0 else 4 * x d * (x 0 * x j)| ≤ 4 * S ^ 3 := by
              split_ifs
              · simp; positivity
              · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                have hm : |x d| * |x 0| * |x j| ≤ S ^ 3 := by
                  calc |x d| * |x 0| * |x j| ≤ S * S * S :=
                        mul_le_mul (mul_le_mul (hxi d) (hxi 0) (abs_nonneg _) (by positivity))
                          (hxi j) (abs_nonneg _) (by positivity)
                    _ = S ^ 3 := by ring
                linarith
            have ha := abs_add_le
              (-2 * (if (0 : Fin 4) = d then x j else 0) + -2 * (if j = d then x 0 else 0))
              (if d = 0 then 0 else 4 * x d * (x 0 * x j))
            have hb := abs_add_le
              (-2 * (if (0 : Fin 4) = d then x j else 0))
              (-2 * (if j = d then x 0 else 0))
            have hS13 : S ≤ S ^ 3 :=
              (pow_one S).symm.trans_le (pow_le_pow_right₀ hS1 (by decide : 1 ≤ 3))
            linarith
          have hpdQ_bd : |pd c Q x| ≤ 16 * S ^ 2 := by
            have d1 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                -2 * (if (0 : Fin 4) = d then z j else 0)) x := by
              split_ifs; exact ((hp_sm j).differentiable (by simp) x).const_mul (-2)
              exact differentiableAt_const ((-2 : ℝ) * 0)
            have d2 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                -2 * (if j = d then z 0 else 0)) x := by
              split_ifs; exact ((hp_sm 0).differentiable (by simp) x).const_mul (-2)
              exact differentiableAt_const ((-2 : ℝ) * 0)
            have d3 : DifferentiableAt ℝ (fun z : MinkowskiSpace =>
                if d = 0 then 0 else 4 * z d * (z 0 * z j)) x := by
              split_ifs; exact differentiableAt_const (0 : ℝ)
              exact (((hp_sm d).differentiable (by simp) x).const_mul 4).fun_mul
                (((hp_sm 0).mul (hp_sm j)).differentiable (by simp) x)
            have b1 : |pd c (fun z : MinkowskiSpace =>
                -2 * (if (0 : Fin 4) = d then z j else 0)) x| ≤ 2 := by
              split_ifs
              · rw [pd_const_mul (-2) ((hp_sm j).differentiable (by simp) x) c, pd_coord]
                split_ifs <;> norm_num
              · rw [show (fun _ : MinkowskiSpace => (-2 : ℝ) * 0) = fun _ => 0 by ext; ring,
                  pd_const]; norm_num
            have b2 : |pd c (fun z : MinkowskiSpace =>
                -2 * (if j = d then z 0 else 0)) x| ≤ 2 := by
              split_ifs
              · rw [pd_const_mul (-2) ((hp_sm 0).differentiable (by simp) x) c, pd_coord]
                split_ifs <;> norm_num
              · rw [show (fun _ : MinkowskiSpace => (-2 : ℝ) * 0) = fun _ => 0 by ext; ring,
                  pd_const]; norm_num
            have b3 : |pd c (fun z : MinkowskiSpace =>
                if d = 0 then 0 else 4 * z d * (z 0 * z j)) x| ≤ 12 * S ^ 2 := by
              split_ifs
              · rw [pd_const]; positivity
              · have heq : (fun z : MinkowskiSpace => 4 * z d * (z 0 * z j)) =
                    fun z => 4 * (z d * (z 0 * z j)) := funext fun z => by ring
                have hdd := (hp_sm d).differentiable (by simp) x
                have hd0j := ((hp_sm 0).mul (hp_sm j)).differentiable (by simp) x
                rw [heq, pd_const_mul 4 (hdd.fun_mul hd0j) c, pd_mul hdd hd0j, pd_coord,
                  pd_coord_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
                have ha : |(if d = c then (1 : ℝ) else 0) * (x 0 * x j)| ≤ S ^ 2 := by
                  split_ifs
                  · rw [one_mul, abs_mul]; rw [sq]
                    exact mul_le_mul (hxi 0) (hxi j) (abs_nonneg _) (by positivity)
                  · simp; positivity
                have hb : |x d * ((if (0 : Fin 4) = c then x j else 0) +
                    (if j = c then x 0 else 0))| ≤ 2 * S ^ 2 := by
                  rw [abs_mul]
                  have hs : |(if (0 : Fin 4) = c then x j else 0) +
                      (if j = c then x 0 else 0)| ≤ 2 * S := by
                    have t := abs_add_le (if (0 : Fin 4) = c then x j else 0)
                      (if j = c then x 0 else 0)
                    have t1 : |if (0 : Fin 4) = c then x j else 0| ≤ S := by
                      split_ifs <;> simp [hxi, zero_le_one.trans hS1]
                    have t2 : |if j = c then x 0 else 0| ≤ S := by
                      split_ifs <;> simp [hxi, zero_le_one.trans hS1]
                    linarith
                  calc |x d| * |(if (0 : Fin 4) = c then x j else 0) +
                          (if j = c then x 0 else 0)|
                      ≤ S * (2 * S) := mul_le_mul (hxi d) hs (abs_nonneg _) (by positivity)
                    _ = 2 * S ^ 2 := by ring
                have t := abs_add_le ((if d = c then (1 : ℝ) else 0) * (x 0 * x j))
                  (x d * ((if (0 : Fin 4) = c then x j else 0) + (if j = c then x 0 else 0)))
                linarith
            dsimp only [Q]
            rw [pd_add (d1.fun_add d2) d3 c, pd_add d1 d2 c]
            have ha := abs_add_le
              (pd c (fun z : MinkowskiSpace => -2 * (if (0 : Fin 4) = d then z j else 0)) x +
                pd c (fun z : MinkowskiSpace => -2 * (if j = d then z 0 else 0)) x)
              (pd c (fun z : MinkowskiSpace => if d = 0 then 0 else 4 * z d * (z 0 * z j)) x)
            have hb := abs_add_le
              (pd c (fun z : MinkowskiSpace => -2 * (if (0 : Fin 4) = d then z j else 0)) x)
              (pd c (fun z : MinkowskiSpace => -2 * (if j = d then z 0 else 0)) x)
            have h1S2 : 1 ≤ S ^ 2 := by nlinarith
            linarith
          have hfact : pd c Q x * staticGaussianPot x +
              Q x * (if c = 0 then 0 else -2 * x c * staticGaussianPot x) =
              (pd c Q x + Q x * (if c = 0 then 0 else -2 * x c)) * staticGaussianPot x := by
            split_ifs <;> ring
          rw [hfact, abs_mul, abs_of_pos hgp]
          have h2nd : |Q x * (if c = 0 then 0 else -2 * x c)| ≤ 16 * S ^ 4 := by
            split_ifs
            · simp; positivity
            · have h2 : |(-2 : ℝ)| = 2 := by norm_num
              rw [abs_mul, abs_mul, h2]
              calc |Q x| * (2 * |x c|) ≤ (8 * S ^ 3) * (2 * S) :=
                    mul_le_mul hQ_bd (by linarith [hxi c]) (by positivity) (by positivity)
                _ = 16 * S ^ 4 := by ring
          have htri := abs_add_le (pd c Q x) (Q x * (if c = 0 then 0 else -2 * x c))
          exact mul_le_mul_of_nonneg_right (by linarith) hgp.le
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · subst ha; subst hb
        have hfun : (fun z => h z 0 0) = fun z => 2 * staticGaussianPot z :=
          funext fun z => by rw [hh_entry]; simp
        rw [hfun]
        have h1 : pd d (fun z => 2 * staticGaussianPot z) = fun z => 2 * pd d staticGaussianPot z :=
          funext fun z => pd_const_mul 2 (contDiff_staticGaussianPot.differentiable (by simp) z) d
        constructor
        · rw [pd_const_mul 2 (contDiff_staticGaussianPot.differentiable (by simp) x) c,
            pd_staticGaussianPot]
          split_ifs
          · rw [mul_zero, abs_zero]; positivity
          · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hgp, ← mul_assoc]
            have : 2 * (2 * |x c|) ≤ 64 * S ^ 4 := by linarith [hxi c]
            exact mul_le_mul_of_nonneg_right this hgp.le
        · rw [h1, pd_const_mul 2 (differentiableAt_of_smoothOn isOpen_univ
              (smooth_pd isOpen_univ contDiff_staticGaussianPot.contDiffOn d) (mem_univ x)) c,
            pd_pd_staticGaussianPot]
          split_ifs
          · rw [mul_zero, abs_zero]; positivity
          · rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_of_pos hgp, ← mul_assoc]
            have hm : |x c * x d| ≤ S ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul (hxi c) (hxi d) (abs_nonneg _) (by positivity)
            have ht : |-2 + 4 * x c * x d| ≤ 6 * S ^ 2 := by
              have t := abs_add_le (-2 : ℝ) (4 * x c * x d)
              have h2 : |(-2 : ℝ)| = 2 := by norm_num
              have h4 : |4 * x c * x d| = 4 * |x c * x d| := by
                rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              rw [h2, h4] at t
              have h1S2 : 1 ≤ S ^ 2 := by nlinarith
              linarith
            have h2t : 2 * |-2 + 4 * x c * x d| ≤ 64 * S ^ 4 := by linarith
            exact mul_le_mul_of_nonneg_right h2t hgp.le
          · rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_of_pos hgp, ← mul_assoc]
            have hm : |x c * x d| ≤ S ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul (hxi c) (hxi d) (abs_nonneg _) (by positivity)
            have ht : |0 + 4 * x c * x d| ≤ 4 * S ^ 2 := by
              rw [zero_add, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              linarith
            have h2t : 2 * |0 + 4 * x c * x d| ≤ 64 * S ^ 4 := by linarith
            exact mul_le_mul_of_nonneg_right h2t hgp.le
      · subst ha
        have hfun : (fun z => h z 0 b) = fun z => -2 * (z 0 * z b * staticGaussianPot z) :=
          funext fun z => by rw [hh_entry]; simp [hb]; ring
        rw [hfun]; exact hterm_0j b
      · subst hb
        have hfun : (fun z => h z a 0) = fun z => -2 * (z 0 * z a * staticGaussianPot z) :=
          funext fun z => by rw [hh_entry]; simp [ha]; ring
        rw [hfun]; exact hterm_0j a
      · have hfun : (fun z => h z a b) = fun _ => 0 :=
          funext fun z => by rw [hh_entry]; simp [ha, hb]
        rw [hfun]
        have h0 : pd d (fun _ : MinkowskiSpace => (0 : ℝ)) = fun _ => 0 :=
          funext fun _ => pd_const 0 d
        rw [h0, pd_const, abs_zero]
        exact ⟨by positivity, by positivity⟩
    refine ⟨hh_sm, hh_symm, fun g s => ?_, fun g => ?_⟩
    · obtain ⟨C, hC_nn, hC⟩ := staticGaussian_poly_plane_decay 4 g s
      refine ⟨64 * C, fun y a b c d => ?_⟩
      have h1y : (1 + ‖y‖) ^ 2 ≤ (1 + ‖y‖) ^ 3 := by
        have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
        nlinarith
      constructor
      · calc |pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ 64 * ((1 + |LinearizedAreaIdentity.poincareEdgeParam g s y 0| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 1| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 2| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 3|) ^ 4 *
                staticGaussianPot (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
              simpa only [mul_assoc] using (hpd_poly _ a b c d).1
          _ ≤ 64 * (C / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left (hC y) (by norm_num)
          _ = 64 * C / (1 + ‖y‖) ^ 3 := by ring
          _ ≤ 64 * C / (1 + ‖y‖) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1y
      · calc |pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ 64 * ((1 + |LinearizedAreaIdentity.poincareEdgeParam g s y 0| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 1| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 2| +
                |LinearizedAreaIdentity.poincareEdgeParam g s y 3|) ^ 4 *
                staticGaussianPot (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
              simpa only [mul_assoc] using (hpd_poly _ a b c d).2
          _ ≤ 64 * (C / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left (hC y) (by norm_num)
          _ = 64 * C / (1 + ‖y‖) ^ 3 := by ring
    · have h0 : (fun z : ℝ × (Fin 2 → ℝ) =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
        funext z
        have hm : LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) = 0 := by
          ext a b; exact hric0 _ a b
        rw [hm]; simp [quad]
      rw [h0]; exact integrable_zero _ _ _
  have hbal_str : OpenStep_L10_StressAreaBalance G h 0 :=
    link2_linearized_einstein_to_stress_balance hG hadm openStep_conservedDecayingMatter_zero
      fun x a b => by rw [hEin0 x a b]; simp
  have hbal_coh : OpenStep_L10_CoherentAreaBalance m hm G h 0 := by
    have hiff := (link1_vacuum_coherent_entropy_to_stress_balance hm G h 0).2.2
    have hT0 : ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 = 0 :=
      funext (classicalWaveStressEnergy_zero_eq_zero m hm)
    rw [hT0] at hiff
    exact hiff.mpr hbal_str
  have hnewt : newtonPotential h = fun z => -staticGaussianPot z := by
    funext z; unfold newtonPotential; rw [hh_entry]; simp
  have hstat : OpenStep_QuasiStaticPotential h := by
    intro x
    have h1 : pd 0 (newtonPotential h) = fun _ => 0 := by
      funext z
      rw [hnewt, show (fun w => -staticGaussianPot w) = fun w => (-1 : ℝ) * staticGaussianPot w by
          ext w; ring,
        pd_const_mul (-1) (contDiff_staticGaussianPot.differentiable (by simp) z) 0,
        pd_staticGaussianPot]
      simp
    rw [h1, pd_const]
  have hbar00 : (fun z => traceReversed h z 0 0) = staticGaussianPot := by
    funext z
    unfold traceReversed
    rw [metricTraceFlat_eq_diag]
    simp [Matrix.sub_apply, smul_eq_mul, hh_entry, minkowskiMat, minkowskiDiag]
    ring
  have hbox0 : flatDalembertian (fun z => traceReversed h z 0 0) 0 = -6 := by
    rw [hbar00]
    unfold flatDalembertian
    simp only [Fin.sum_univ_four, pd_pd_staticGaussianPot, minkowskiMat, Matrix.of_apply,
      minkowskiDiag, staticGaussianPot, Pi.zero_apply, ↓reduceIte, Fin.reduceEq, or_self]
    norm_num
  have hlap0 : spatialLaplacian (newtonPotential h) 0 = 6 := by
    have h1 : ∀ i : Fin 3, pd i.succ (pd i.succ (newtonPotential h)) 0 =
        -pd i.succ (pd i.succ staticGaussianPot) 0 := fun i => by
      have hneg : newtonPotential h = fun z => (-1 : ℝ) * staticGaussianPot z := by
        rw [hnewt]; ext z; ring
      have hp1 : pd i.succ (newtonPotential h) = fun z => (-1 : ℝ) * pd i.succ staticGaussianPot z :=
        funext fun z => by
          rw [hneg, pd_const_mul (-1) (contDiff_staticGaussianPot.differentiable (by simp) z) i.succ]
      rw [hp1, pd_const_mul (-1) (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ contDiff_staticGaussianPot.contDiffOn i.succ) (mem_univ 0)) i.succ]
      ring
    unfold spatialLaplacian
    rw [Fin.sum_univ_three, h1 0, h1 1, h1 2]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
    rw [pd_pd_staticGaussianPot 1 1 0, pd_pd_staticGaussianPot 2 2 0,
      pd_pd_staticGaussianPot 3 3 0]
    norm_num [staticGaussianPot]
  have hnot_gauge : ¬ OpenStep_HarmonicGauge h := by
    intro hg
    have hw := (link3_linearized_einstein_to_harmonic_wave_eq (G := G) (T := 0)
      hh_sm hh_symm hg (fun x a b => by rw [hEin0 x a b]; simp)).1 0 0 0
    simp only [Pi.zero_apply, Matrix.zero_apply, mul_zero] at hw
    linarith
  exact ⟨hadm, openStep_conservedDecayingMatter_zero, hbal_coh, hbal_str, hnot_gauge, hstat,
    openStep_pressurelessSource_zero, hEin0, by rw [hbox0]; norm_num, by rw [hlap0]; norm_num⟩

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
  intro h T
  obtain ⟨hadm, hgauge, hstat, hEin00, hEin_sp_sum, hR_eq, hlap0⟩ := staticGaussianStress_properties
  let S : MinkowskiSpace → ℝ := fun x =>
    (16 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 - 80 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + 60) *
      staticGaussianPot x
  have h8piG_ne : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
  have hT_decomp : ∀ x : MinkowskiSpace,
      nonconservedPressurelessEightPiG x =
        LinearizedAreaIdentity.linEinsteinMatrix h x + ((1 / 3 : ℝ) * S x) • minkowskiMat (d := 4) := by
    intro x
    ext a b
    unfold nonconservedPressurelessEightPiG
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      LinearizedAreaIdentity.linRicciMatrix, LinearizedAreaIdentity.linEinsteinMatrix,
      Matrix.of_apply, linEinstein]
    rw [hR_eq x]
    dsimp only [S]
    ring
  have hpres : OpenStep_PressurelessSource T := by
    intro x
    have hsum : ∑ i : Fin 3, nonconservedPressurelessEightPiG x i.succ i.succ = 0 := by
      simp only [hT_decomp x, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        LinearizedAreaIdentity.linEinsteinMatrix, Matrix.of_apply, Finset.sum_add_distrib]
      have hη : ∑ i : Fin 3, (1 / 3 : ℝ) * S x * minkowskiMat (d := 4) i.succ i.succ = S x := by
        simp only [Fin.sum_univ_three, minkowskiMat, Matrix.of_apply, minkowskiDiag,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hEin_sp_sum x, hη]
      dsimp only [S]
      ring
    simp only [T, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
  have hbal : OpenStep_L10_StressAreaBalance G h T := by
    refine ⟨hG, fun g s => ?_⟩
    have hk_null : quad (minkowskiMat (d := 4)) (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) = 0 := by
      rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
      exact (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1
    have hq_eq : ∀ y : Fin 2 → ℝ,
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) =
          (1 / (8 * Real.pi * G)) *
            quad (LinearizedAreaIdentity.linRicciMatrix h
                (LinearizedAreaIdentity.poincareEdgeParam g s y))
              (LinearizedAreaIdentity.poincareNullDir g)
              (LinearizedAreaIdentity.poincareNullDir g) := fun y => by
      simp only [T, nonconservedPressurelessEightPiG, quad, Matrix.smul_mulVec, Matrix.sub_mulVec,
        dotProduct_smul, dotProduct_sub, smul_eq_mul]
      rw [show (LinearizedAreaIdentity.poincareNullDir g ⬝ᵥ
          (minkowskiMat (d := 4) *ᵥ LinearizedAreaIdentity.poincareNullDir g)) = 0 from hk_null,
        mul_zero, sub_zero]
    simp_rw [hq_eq]
    rw [integral_const_mul, LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hadm g s]
    have h4G : (4 * G : ℝ) ≠ 0 := by positivity
    field_simp [h8piG_ne, h4G]
    ring
  have hdiv_ne : PlanesToLinearizedEinstein.flatDiv T 1 ![0, 1, 0, 0] ≠ 0 := by
    have hp_sm : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : MinkowskiSpace => x i) := fun i =>
      (ContinuousLinearMap.proj i : MinkowskiSpace →L[ℝ] ℝ).contDiff
    have hr2_sm : ContDiff ℝ ∞ (fun x : MinkowskiSpace => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :=
      (((hp_sm 1).pow 2).add ((hp_sm 2).pow 2)).add ((hp_sm 3).pow 2)
    have hS_sm : ContDiff ℝ ∞ S :=
      (((contDiff_const.mul (hr2_sm.pow 2)).sub (contDiff_const.mul hr2_sm)).add
        contDiff_const).mul contDiff_staticGaussianPot
    have hG_sm : Smooth Set.univ (LinearizedAreaIdentity.linEinsteinMatrix h) :=
      PlanesToLinearizedEinstein.smooth_linEinsteinMatrix isOpen_univ hadm.smooth
    have hηS_sm : Smooth Set.univ (fun z => ((1 / 3 : ℝ) * S z) • minkowskiMat (d := 4)) :=
      fun a b => ((contDiff_const.mul hS_sm).mul contDiff_const).contDiffOn
    have hdiv_8piG : PlanesToLinearizedEinstein.flatDiv nonconservedPressurelessEightPiG 1
        ![0, 1, 0, 0] = (1 / 3 : ℝ) * pd 1 S ![0, 1, 0, 0] := by
      have hfun : nonconservedPressurelessEightPiG = fun z =>
          LinearizedAreaIdentity.linEinsteinMatrix h z +
            ((1 / 3 : ℝ) * S z) • minkowskiMat (d := 4) := funext hT_decomp
      rw [hfun]
      unfold PlanesToLinearizedEinstein.flatDiv
      have hadd : ∀ μ : Fin 4,
          pd μ (fun z => (LinearizedAreaIdentity.linEinsteinMatrix h z +
              ((1 / 3 : ℝ) * S z) • minkowskiMat (d := 4)) μ 1) ![0, 1, 0, 0] =
            pd μ (fun z => LinearizedAreaIdentity.linEinsteinMatrix h z μ 1) ![0, 1, 0, 0] +
            minkowskiMat (d := 4) μ 1 * ((1 / 3 : ℝ) * pd μ S ![0, 1, 0, 0]) := fun μ => by
        have h1 : (fun z => (LinearizedAreaIdentity.linEinsteinMatrix h z +
            ((1 / 3 : ℝ) * S z) • minkowskiMat (d := 4)) μ 1) =
            fun z => LinearizedAreaIdentity.linEinsteinMatrix h z μ 1 +
              (minkowskiMat (d := 4) μ 1 * (1 / 3)) * S z := by
          funext z; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [h1, pd_add (hG_sm.apply_differentiableAt isOpen_univ (mem_univ _) μ 1)
            ((hS_sm.differentiable (by simp) _).const_mul _) μ,
          pd_const_mul _ (hS_sm.differentiable (by simp) _) μ]
        ring
      simp_rw [hadd, mul_add, Finset.sum_add_distrib]
      have hbi : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
          pd μ (fun z => LinearizedAreaIdentity.linEinsteinMatrix h z μ 1) ![0, 1, 0, 0] = 0 :=
        PlanesToLinearizedEinstein.linearized_contracted_bianchi isOpen_univ hadm.smooth
          (fun y _ => hadm.symm y) (mem_univ _) 1
      rw [hbi, zero_add]
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
        ↓reduceIte, Fin.reduceEq]
      ring
    have hpdS1 : pd 1 S ![0, 1, 0, 0] = -88 * Real.exp (-1) := by
      let P : MinkowskiSpace → ℝ := fun z =>
        16 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) ^ 2 - 80 * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) + 60
      have hP_sm : ContDiff ℝ ∞ P :=
        ((contDiff_const.mul (hr2_sm.pow 2)).sub (contDiff_const.mul hr2_sm)).add contDiff_const
      have hS_eq : S = fun z => P z * staticGaussianPot z := rfl
      rw [hS_eq, pd_mul (hP_sm.differentiable (by simp) _)
          (contDiff_staticGaussianPot.differentiable (by simp) _) 1,
        pd_staticGaussianPot]
      have hpdP : pd 1 P ![0, 1, 0, 0] = -96 := by
        rw [pd_eq_deriv_line (hP_sm.differentiable (by simp) _) 1]
        have hline : (fun t : ℝ => P (![0, 1, 0, 0] + t • Pi.single 1 1)) =
            fun t => 16 * (1 + t) ^ 4 - 80 * (1 + t) ^ 2 + 60 := by
          funext t
          simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq]
          ring
        rw [hline]
        have ht : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' (0 : ℝ))
        have hd4 : HasDerivAt (fun t : ℝ => (16 : ℝ) * (1 + t) ^ 4)
            ((16 : ℝ) * ((4 : ℕ) * ((1 : ℝ) + 0) ^ (4 - 1) * 1)) 0 := by
          simpa only [Pi.pow_apply] using (ht.pow 4).const_mul (16 : ℝ)
        have hd2 : HasDerivAt (fun t : ℝ => (80 : ℝ) * (1 + t) ^ 2)
            ((80 : ℝ) * ((2 : ℕ) * ((1 : ℝ) + 0) ^ (2 - 1) * 1)) 0 := by
          simpa only [Pi.pow_apply] using (ht.pow 2).const_mul (80 : ℝ)
        have hd : HasDerivAt (fun t : ℝ => 16 * (1 + t) ^ 4 - 80 * (1 + t) ^ 2 + 60)
            ((16 : ℝ) * ((4 : ℕ) * ((1 : ℝ) + 0) ^ (4 - 1) * 1) -
              (80 : ℝ) * ((2 : ℕ) * ((1 : ℝ) + 0) ^ (2 - 1) * 1) + 0) 0 :=
          (hd4.fun_sub hd2).fun_add (hasDerivAt_const (0 : ℝ) (60 : ℝ))
        rw [hd.deriv]; norm_num
      rw [hpdP]
      simp only [P, staticGaussianPot, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq,
        ↓reduceIte]
      norm_num
      ring
    have hdivT : PlanesToLinearizedEinstein.flatDiv T 1 ![0, 1, 0, 0] =
        (1 / (8 * Real.pi * G)) *
          PlanesToLinearizedEinstein.flatDiv nonconservedPressurelessEightPiG 1 ![0, 1, 0, 0] := by
      have hsm_nc : Smooth Set.univ nonconservedPressurelessEightPiG := fun a b => by
        have hfun : (fun z => nonconservedPressurelessEightPiG z a b) = fun z =>
            LinearizedAreaIdentity.linEinsteinMatrix h z a b +
              ((1 / 3 : ℝ) * S z) * minkowskiMat (d := 4) a b := funext fun z => by
          rw [hT_decomp z]; simp
        rw [hfun]
        exact (hG_sm a b).add (((contDiff_const.mul hS_sm).mul contDiff_const).contDiffOn)
      unfold PlanesToLinearizedEinstein.flatDiv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hfun : (fun z => T z μ 1) =
          fun z => (1 / (8 * Real.pi * G)) * nonconservedPressurelessEightPiG z μ 1 := rfl
      rw [hfun, pd_const_mul _ (hsm_nc.apply_differentiableAt isOpen_univ (mem_univ _) μ 1) μ]
      ring
    rw [hdivT, hdiv_8piG, hpdS1]
    exact mul_ne_zero (div_ne_zero one_ne_zero h8piG_ne)
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (Real.exp_pos (-1)).ne'))
  have hnot_T : ¬ OpenStep_ConservedDecayingMatter T := fun hT => hdiv_ne (hT.2.2.1 ![0, 1, 0, 0] 1)
  have h8T0 : 8 * Real.pi * G * T 0 0 0 = -20 := by
    have h1 : 8 * Real.pi * G * T 0 0 0 = nonconservedPressurelessEightPiG 0 0 0 := by
      simp only [T, Matrix.smul_apply, smul_eq_mul]
      field_simp [h8piG_ne]
    rw [h1, hT_decomp 0]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      LinearizedAreaIdentity.linEinsteinMatrix, Matrix.of_apply, S, staticGaussianPot,
      Pi.zero_apply, minkowskiMat, minkowskiDiag, ↓reduceIte]
    change linEinstein staticGaussianStressPerturbation 0 0 0 + _ = _
    rw [hEin00 0]
    norm_num
  refine ⟨hadm, hnot_T, ⟨![0, 1, 0, 0], 1, hdiv_ne⟩, hbal, hgauge, hstat, hpres, ?_, ?_⟩
  · rw [hEin00 0, h8T0]; norm_num
  · rw [hlap0]; linarith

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
  intro h
  obtain ⟨hadm₀, hharm₀, _, hEin₀, _⟩ :=
    LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible 1 one_pos 1
  obtain ⟨hadm, hgauge, hEin⟩ :=
    pullback_admissible_harmonic_vacuum (0, boost23SL2C) (admissible_of_existence hadm₀) hharm₀ hEin₀
  change OpenStep_L07_AdmissiblePerturbation h at hadm
  change OpenStep_HarmonicGauge h at hgauge
  change ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = 0 at hEin
  have hbal : OpenStep_L10_StressAreaBalance G h 0 :=
    link2_linearized_einstein_to_stress_balance hG hadm openStep_conservedDecayingMatter_zero
      fun x a b => by rw [hEin x a b]; simp
  have hwave : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      flatDalembertian (fun z => traceReversed h z a b) x = 0 := fun x a b => by
    have h1 := (link3_linearized_einstein_to_harmonic_wave_eq (G := G) (T := 0)
      hadm.smooth hadm.symm hgauge (fun z i j => by rw [hEin z i j]; simp)).1 x a b
    simpa using h1
  have hpd00_neg : pd 0 (pd 0 (newtonPotential h)) 0 < 0 := by
    have h1 : pd 0 (newtonPotential h) = fun z => -(1 / 2) * pd 0 (fun w => h w 0 0) z := by
      funext z
      exact pd_const_mul (-(1 / 2))
        (hadm.smooth.apply_differentiableAt isOpen_univ (mem_univ z) 0 0) 0
    rw [h1, pd_const_mul (-(1 / 2)) (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (hadm.smooth 0 0) 0) (mem_univ 0)) 0]
    linarith [boostedVacuumGW_pd00_pos]
  have hlap_neg : spatialLaplacian (newtonPotential h) 0 < 0 := by
    have h4 := (link4_harmonic_wave_eq_to_newton_poisson (G := G) (T := 0) hadm.smooth
      (fun x a b => by rw [hwave x a b]; simp)).1 0
    simp only [Pi.zero_apply, Matrix.zero_apply, Finset.sum_const_zero, add_zero, mul_zero] at h4
    linarith
  have hnot_stat : ¬ OpenStep_QuasiStaticPotential h := fun hs => by
    linarith [hs 0]
  exact ⟨hadm, openStep_conservedDecayingMatter_zero, hbal, hgauge, hnot_stat,
    openStep_pressurelessSource_zero, hwave, hpd00_neg, hlap_neg⟩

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
  intro h T
  obtain ⟨hadm, hgauge, hstat, hEin00, hEin_sp_sum, _, hlap0⟩ := staticGaussianStress_properties
  have h8piG_ne : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
  have hG_sm : Smooth Set.univ (LinearizedAreaIdentity.linEinsteinMatrix h) :=
    PlanesToLinearizedEinstein.smooth_linEinsteinMatrix isOpen_univ hadm.smooth
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * T x a b := fun x a b => by
    simp only [T, Matrix.smul_apply, smul_eq_mul, LinearizedAreaIdentity.linEinsteinMatrix,
      Matrix.of_apply]
    field_simp [h8piG_ne]
  have hT_sm : Smooth Set.univ T := fun a b => contDiffOn_const.mul (hG_sm a b)
  have hT_symm : ∀ x, (T x)ᵀ = T x := fun x => by
    simp only [T, Matrix.transpose_smul]
    exact congrArg ((1 / (8 * Real.pi * G)) • ·)
      (PlanesToLinearizedEinstein.linEinsteinMatrix_symm isOpen_univ hadm.smooth
        (fun y _ => hadm.symm y) (mem_univ x))
  have hT_cons : ∀ (x : MinkowskiSpace) (ν : Fin 4),
      PlanesToLinearizedEinstein.flatDiv T ν x = 0 := fun x ν => by
    unfold PlanesToLinearizedEinstein.flatDiv
    have h1 : ∀ μ : Fin 4, pd μ (fun z => T z μ ν) x =
        (1 / (8 * Real.pi * G)) *
          pd μ (fun z => LinearizedAreaIdentity.linEinsteinMatrix h z μ ν) x := fun μ =>
      pd_const_mul _ (hG_sm.apply_differentiableAt isOpen_univ (mem_univ x) μ ν) μ
    simp_rw [h1]
    have hpull : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        ((1 / (8 * Real.pi * G)) *
          pd μ (fun z => LinearizedAreaIdentity.linEinsteinMatrix h z μ ν) x) =
        (1 / (8 * Real.pi * G)) *
          PlanesToLinearizedEinstein.flatDiv (PlanesToLinearizedEinstein.linEinsteinMatrix h) ν x := by
      unfold PlanesToLinearizedEinstein.flatDiv
      rw [Finset.mul_sum]
      have hEm : LinearizedAreaIdentity.linEinsteinMatrix h =
          PlanesToLinearizedEinstein.linEinsteinMatrix h := rfl
      rw [hEm]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hpull, PlanesToLinearizedEinstein.linearized_contracted_bianchi isOpen_univ hadm.smooth
      (fun y _ => hadm.symm y) (mem_univ x) ν, mul_zero]
  have hT_null_eq : ∀ (g : PoincareCover) (x : MinkowskiSpace),
      quad (T x) (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) =
        (1 / (8 * Real.pi * G)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h x)
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := fun g x => by
    rw [quad_linRicci_eq_c_mul_quad_of_linEinstein hEin g x]
    field_simp [h8piG_ne]
  have hT_int : ∀ g : PoincareCover,
      Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) := fun g => by
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => (1 / (8 * Real.pi * G)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := funext fun z => hT_null_eq g _
    rw [hfun]
    exact (hadm.ricci_null_hyperplane_integrable g).const_mul _
  have hT_plane_int : ∀ g : PoincareCover,
      Integrable (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) := fun g => by
    have hfun : (fun y : Fin 2 → ℝ =>
        quad (T (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun y => (1 / (8 * Real.pi * G)) *
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := funext fun y => hT_null_eq g _
    rw [hfun]
    exact (linRicci_plane_integrable_of_admissible hadm g).const_mul _
  have hT_decay : Tendsto (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0)
      atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => T (LinearizedAreaIdentity.stdEdgeParam 0 ![(n : ℝ), 0]) 0 0) =
        fun _ => (0 : ℝ) := funext fun n => by
      simp only [T, Matrix.smul_apply, smul_eq_mul, LinearizedAreaIdentity.linEinsteinMatrix,
        Matrix.of_apply]
      change (1 / (8 * Real.pi * G)) * linEinstein staticGaussianStressPerturbation 0 0 _ = 0
      rw [hEin00, mul_zero]
    rw [hfun]; exact tendsto_const_nhds
  have hT : OpenStep_ConservedDecayingMatter T :=
    ⟨hT_sm, hT_symm, hT_cons, hT_int, hT_plane_int, hT_decay⟩
  have hbal : OpenStep_L10_StressAreaBalance G h T :=
    link2_linearized_einstein_to_stress_balance hG hadm hT hEin
  have hT000 : T 0 0 0 = 0 := by
    change (1 / (8 * Real.pi * G)) * linEinstein staticGaussianStressPerturbation 0 0 0 = 0
    rw [hEin00 0, mul_zero]
  have hnot_pres : ¬ OpenStep_PressurelessSource T := by
    intro hp
    have h0 : (1 / (8 * Real.pi * G)) *
        ∑ i : Fin 3, linEinstein staticGaussianStressPerturbation i.succ i.succ 0 = 0 := by
      have hp0 := hp 0
      simp only [T, Matrix.smul_apply, smul_eq_mul, LinearizedAreaIdentity.linEinsteinMatrix,
        Matrix.of_apply, ← Finset.mul_sum] at hp0
      exact hp0
    rw [hEin_sp_sum 0] at h0
    simp only [staticGaussianPot, Pi.zero_apply] at h0
    have hval : -((16 * (0 ^ 2 + 0 ^ 2 + 0 ^ 2) ^ 2 - 80 * (0 ^ 2 + 0 ^ 2 + 0 ^ 2) + 60) *
        Real.exp (-(0 ^ 2 + 0 ^ 2 + 0 ^ 2))) = (-60 : ℝ) := by norm_num
    rw [hval] at h0
    have hne : (1 / (8 * Real.pi * G)) * (-60 : ℝ) ≠ 0 :=
      mul_ne_zero (div_ne_zero one_ne_zero h8piG_ne) (by norm_num)
    exact hne h0
  refine ⟨hadm, hT, hbal, hgauge, hstat, hnot_pres, hT000, ?_⟩
  rw [hlap0, hT000, mul_zero]
  norm_num

end PerHypothesisNecessityCounterexamples

section HarmonicSolutionAreaDivergence

private def areaKernelMinus (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum) : ℝ :=
  LinearizedEinsteinExistence.kernelMinus m hm p q 0 0 -
    LinearizedEinsteinExistence.kernelMinus m hm p q 1 1

private def areaKernelPlus (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum) : ℝ :=
  LinearizedEinsteinExistence.kernelPlus m hm p q 0 0 -
    LinearizedEinsteinExistence.kernelPlus m hm p q 1 1

private def gaussKernel2 (ε a b : ℝ) : ℝ :=
  (1 / ε) * Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε)

private theorem areaKernelMinus_eq (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum) :
    areaKernelMinus m hm p q = (2 * Real.pi) ^ 2 * (p 1 * q 1 + p 2 * q 2 + m ^ 2) := by
  unfold areaKernelMinus LinearizedEinsteinExistence.kernelMinus
    LinearizedEinsteinExistence.waveMomentum4
  simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq,
    lorentzInner_apply]
  have h0 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 0 = onShellEnergy m hm r := fun _ => rfl
  have h1 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 1 = r 0 := fun _ => rfl
  have h2 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 2 = r 1 := fun _ => rfl
  have h3 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 3 = r 2 := fun _ => rfl
  rw [h0 p, h0 q, h1 p, h1 q, h2 p, h2 q, h3 p, h3 q]
  ring

private theorem areaKernelPlus_eq (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum) :
    areaKernelPlus m hm p q = (2 * Real.pi) ^ 2 * (p 1 * q 1 + p 2 * q 2 - m ^ 2) := by
  unfold areaKernelPlus LinearizedEinsteinExistence.kernelPlus
    LinearizedEinsteinExistence.waveMomentum4
  simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq,
    lorentzInner_apply]
  have h0 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 0 = onShellEnergy m hm r := fun _ => rfl
  have h1 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 1 = r 0 := fun _ => rfl
  have h2 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 2 = r 1 := fun _ => rfl
  have h3 : ∀ r : PauliJordan.Momentum, massShellEmbed m hm r 3 = r 2 := fun _ => rfl
  rw [h0 p, h0 q, h1 p, h1 q, h2 p, h2 q, h3 p, h3 q]
  ring

private theorem abs_coord_le_onShellEnergy (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum)
    (i : Fin 3) : |p i| ≤ onShellEnergy m hm p := by
  have h1 : |p i| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  have h2 : ‖p‖ ≤ onShellEnergy m hm p := by
    have hsq : ‖p‖ ^ 2 ≤ onShellEnergy m hm p ^ 2 := by
      rw [onShellEnergy_sq]; linarith [sq_nonneg m]
    nlinarith [norm_nonneg p, onShellEnergy_pos m hm p]
  exact h1.trans h2

private theorem abs_kernelMinus_le_local (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum)
    (a b : Fin 4) :
    |LinearizedEinsteinExistence.kernelMinus m hm p q a b| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
  have hwc : ∀ (r : PauliJordan.Momentum) (μ : Fin 4),
      |LinearizedEinsteinExistence.waveMomentum4 m hm r μ| ≤
        2 * Real.pi * onShellEnergy m hm r := fun r μ => by
    unfold LinearizedEinsteinExistence.waveMomentum4
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    fin_cases μ
    · change |onShellEnergy m hm r| ≤ onShellEnergy m hm r
      rw [abs_of_pos (onShellEnergy_pos m hm r)]
    · exact abs_coord_le_onShellEnergy m hm r 0
    · exact abs_coord_le_onShellEnergy m hm r 1
    · exact abs_coord_le_onShellEnergy m hm r 2
  have hwp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hwq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have h2pi : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hprod : ∀ μ ν : Fin 4,
      |LinearizedEinsteinExistence.waveMomentum4 m hm p μ *
          LinearizedEinsteinExistence.waveMomentum4 m hm q ν| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := fun μ ν => by
    rw [abs_mul]
    calc |LinearizedEinsteinExistence.waveMomentum4 m hm p μ| *
          |LinearizedEinsteinExistence.waveMomentum4 m hm q ν|
        ≤ (2 * Real.pi * onShellEnergy m hm p) * (2 * Real.pi * onShellEnergy m hm q) :=
          mul_le_mul (hwc p μ) (hwc q ν) (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have hlin : |lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
      (LinearizedEinsteinExistence.waveMomentum4 m hm q)| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [lorentzInner_apply]
    have t1 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0) +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 2 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 3 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 3)
    have t2 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0) +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 2 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 2)
    have t3 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0))
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1)
    have h0 : |-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
        LinearizedEinsteinExistence.waveMomentum4 m hm q 0)| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_neg]; exact hprod 0 0
    linarith [hprod 1 1, hprod 2 2, hprod 3 3]
  have hm_le : (2 * Real.pi * m) ^ 2 ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    have h1 := onShellEnergy_ge_mass m hm p
    have h2 := onShellEnergy_ge_mass m hm q
    have hmm : m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by nlinarith
    calc (2 * Real.pi * m) ^ 2 = (2 * Real.pi) ^ 2 * m ^ 2 := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (onShellEnergy m hm p * onShellEnergy m hm q) :=
          mul_le_mul_of_nonneg_left hmm h2pi.le
      _ = (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have hη : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> norm_num [minkowskiMat, minkowskiDiag]
  unfold LinearizedEinsteinExistence.kernelMinus
  have tsub := abs_sub_le
    ((1 / 2 : ℝ) * (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b +
      LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a)) 0
    ((1 / 2 : ℝ) * minkowskiMat (d := 4) a b *
      (lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2))
  rw [sub_zero, zero_sub, abs_neg] at tsub
  have ha1 : |(1 / 2 : ℝ) * (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b +
      LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a)| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t := abs_add_le
      (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a)
    linarith [hprod a b, hprod b a]
  have ha2 : |(1 / 2 : ℝ) * minkowskiMat (d := 4) a b *
      (lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      3 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2| ≤
        5 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      have t := abs_add_le
        (lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
          (LinearizedEinsteinExistence.waveMomentum4 m hm q)) ((2 * Real.pi * m) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (2 * Real.pi * m))] at t
      linarith
    have hhm := mul_le_mul hη hsum (abs_nonneg _) zero_le_one
    nlinarith [mul_pos h2pi (mul_pos hwp hwq)]
  linarith

private theorem abs_kernelPlus_le_local (m : ℝ) (hm : 0 < m) (p q : PauliJordan.Momentum)
    (a b : Fin 4) :
    |LinearizedEinsteinExistence.kernelPlus m hm p q a b| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
  have h1 := abs_kernelMinus_le_local m hm p q a b
  have h2 : |areaKernelPlus m hm p q| ≤
      3 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [areaKernelPlus_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
    have hwp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    have hwq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
    have hp1 := abs_coord_le_onShellEnergy m hm p 1
    have hq1 := abs_coord_le_onShellEnergy m hm q 1
    have hp2 := abs_coord_le_onShellEnergy m hm p 2
    have hq2 := abs_coord_le_onShellEnergy m hm q 2
    have hm1 := onShellEnergy_ge_mass m hm p
    have hm2 := onShellEnergy_ge_mass m hm q
    have h11 : |p 1 * q 1| ≤ onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_mul]; exact mul_le_mul hp1 hq1 (abs_nonneg _) hwp.le
    have h22 : |p 2 * q 2| ≤ onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_mul]; exact mul_le_mul hp2 hq2 (abs_nonneg _) hwp.le
    have hmm : |m ^ 2| ≤ onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_of_nonneg (sq_nonneg m)]; nlinarith
    have t1 := abs_sub_le (p 1 * q 1 + p 2 * q 2) 0 (m ^ 2)
    rw [sub_zero, zero_sub, abs_neg] at t1
    have t2 := abs_add_le (p 1 * q 1) (p 2 * q 2)
    have hsum : |p 1 * q 1 + p 2 * q 2 - m ^ 2| ≤
        3 * (onShellEnergy m hm p * onShellEnergy m hm q) := by linarith
    calc (2 * Real.pi) ^ 2 * |p 1 * q 1 + p 2 * q 2 - m ^ 2|
        ≤ (2 * Real.pi) ^ 2 * (3 * (onShellEnergy m hm p * onShellEnergy m hm q)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have hwc : ∀ (r : PauliJordan.Momentum) (μ : Fin 4),
      |LinearizedEinsteinExistence.waveMomentum4 m hm r μ| ≤
        2 * Real.pi * onShellEnergy m hm r := fun r μ => by
    unfold LinearizedEinsteinExistence.waveMomentum4
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    fin_cases μ
    · change |onShellEnergy m hm r| ≤ onShellEnergy m hm r
      rw [abs_of_pos (onShellEnergy_pos m hm r)]
    · exact abs_coord_le_onShellEnergy m hm r 0
    · exact abs_coord_le_onShellEnergy m hm r 1
    · exact abs_coord_le_onShellEnergy m hm r 2
  have hwp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
  have hwq : 0 < onShellEnergy m hm q := onShellEnergy_pos m hm q
  have h2pi : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hprod : ∀ μ ν : Fin 4,
      |LinearizedEinsteinExistence.waveMomentum4 m hm p μ *
          LinearizedEinsteinExistence.waveMomentum4 m hm q ν| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := fun μ ν => by
    rw [abs_mul]
    calc |LinearizedEinsteinExistence.waveMomentum4 m hm p μ| *
          |LinearizedEinsteinExistence.waveMomentum4 m hm q ν|
        ≤ (2 * Real.pi * onShellEnergy m hm p) * (2 * Real.pi * onShellEnergy m hm q) :=
          mul_le_mul (hwc p μ) (hwc q ν) (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have hlin : |lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
      (LinearizedEinsteinExistence.waveMomentum4 m hm q)| ≤
      4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [lorentzInner_apply]
    have t1 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0) +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 2 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 3 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 3)
    have t2 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0) +
        LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 2 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 2)
    have t3 := abs_add_le
      (-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 0))
      (LinearizedEinsteinExistence.waveMomentum4 m hm p 1 *
          LinearizedEinsteinExistence.waveMomentum4 m hm q 1)
    have h0 : |-(LinearizedEinsteinExistence.waveMomentum4 m hm p 0 *
        LinearizedEinsteinExistence.waveMomentum4 m hm q 0)| ≤
        (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      rw [abs_neg]; exact hprod 0 0
    linarith [hprod 1 1, hprod 2 2, hprod 3 3]
  have hm_le : (2 * Real.pi * m) ^ 2 ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    have h1' := onShellEnergy_ge_mass m hm p
    have h2' := onShellEnergy_ge_mass m hm q
    have hmm : m ^ 2 ≤ onShellEnergy m hm p * onShellEnergy m hm q := by nlinarith
    calc (2 * Real.pi * m) ^ 2 = (2 * Real.pi) ^ 2 * m ^ 2 := by ring
      _ ≤ (2 * Real.pi) ^ 2 * (onShellEnergy m hm p * onShellEnergy m hm q) :=
          mul_le_mul_of_nonneg_left hmm h2pi.le
      _ = (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by ring
  have hη : |minkowskiMat (d := 4) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> norm_num [minkowskiMat, minkowskiDiag]
  unfold LinearizedEinsteinExistence.kernelPlus
  have tadd := abs_add_le
    ((1 / 2 : ℝ) * (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b +
      LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a))
    ((1 / 2 : ℝ) * minkowskiMat (d := 4) a b *
      (-lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2))
  have ha1 : |(1 / 2 : ℝ) * (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b +
      LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a)| ≤
      (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t := abs_add_le
      (LinearizedEinsteinExistence.waveMomentum4 m hm p a *
        LinearizedEinsteinExistence.waveMomentum4 m hm q b)
      (LinearizedEinsteinExistence.waveMomentum4 m hm p b *
        LinearizedEinsteinExistence.waveMomentum4 m hm q a)
    linarith [hprod a b, hprod b a]
  have ha2 : |(1 / 2 : ℝ) * minkowskiMat (d := 4) a b *
      (-lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2)| ≤
      3 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |-lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
        (LinearizedEinsteinExistence.waveMomentum4 m hm q) + (2 * Real.pi * m) ^ 2| ≤
        5 * (2 * Real.pi) ^ 2 * onShellEnergy m hm p * onShellEnergy m hm q := by
      have t := abs_add_le
        (-lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm p)
          (LinearizedEinsteinExistence.waveMomentum4 m hm q)) ((2 * Real.pi * m) ^ 2)
      rw [abs_neg, abs_of_nonneg (sq_nonneg (2 * Real.pi * m))] at t
      linarith
    have hhm := mul_le_mul hη hsum (abs_nonneg _) zero_le_one
    nlinarith [mul_pos h2pi (mul_pos hwp hwq)]
  linarith [h1, h2]

private theorem integrable_energy_pow_mul_restriction_local (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    Integrable (fun p : PauliJordan.Momentum =>
      onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖) volume := by
  have htg : Function.HasTemperateGrowth
      (fun p : PauliJordan.Momentum => (onShellEnergy m hm p : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
  let g : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun p : PauliJordan.Momentum => (onShellEnergy m hm p : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  refine (g.integrable (μ := volume)).norm.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [g]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, massShellRestrictionSchwartz_eq]

private theorem bdd_energy_pow_mul_restriction_local (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : PauliJordan.Momentum,
      onShellEnergy m hm p ^ n * ‖massShellRestrictionFn m hm f p‖ ≤ M := by
  have htg : Function.HasTemperateGrowth
      (fun p : PauliJordan.Momentum => (onShellEnergy m hm p : ℂ) ^ n) :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
  let g : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun p : PauliJordan.Momentum => (onShellEnergy m hm p : ℂ) ^ n)
      (massShellRestrictionSchwartz m hm f)
  refine ⟨SchwartzMap.seminorm ℝ 0 0 g, apply_nonneg _ _, fun p => ?_⟩
  have h := SchwartzMap.le_seminorm ℝ 0 0 g p
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
  dsimp only [g] at h
  rwa [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (onShellEnergy_pos m hm p).le, massShellRestrictionSchwartz_eq] at h

private def invNormSqBallFn (u : PauliJordan.Momentum) : ℝ :=
  if ‖u‖ < 1 then (‖u‖ ^ 2)⁻¹ else (0 : ℝ)

private def invSubNormSqMulFn (g₁ g₂ : PauliJordan.Momentum → ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2)

private theorem integrable_inv_norm_sq_ball_local :
    Integrable invNormSqBallFn volume := by
  have hball : IntegrableOn (fun u : PauliJordan.Momentum => (‖u‖ ^ 2)⁻¹)
      (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (E := PauliJordan.Momentum) (C := 1) (α := 2) (r := 1)
      (by simp) (by norm_num [finrank_euclideanSpace_fin]) ?_ ?_
    · filter_upwards with u
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), one_mul,
        Real.rpow_neg (norm_nonneg u), Real.rpow_two]
    · exact ((continuous_norm.pow 2).measurable.inv).aestronglyMeasurable
  have hind := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hball
  refine hind.congr (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : ‖u‖ < 1 <;> simp [invNormSqBallFn, Metric.mem_ball, dist_zero_right, hu]

private theorem integrable_inv_sub_norm_sq_mul_prod_local (m : ℝ) (hm : 0 < m)
    (g₁ g₂ : PauliJordan.Momentum → ℝ) (hg₁_meas : Measurable g₁) (hg₂_meas : Measurable g₂)
    (hg₁_nn : ∀ p, 0 ≤ g₁ p) (hg₂_nn : ∀ q, 0 ≤ g₂ q)
    (hg₁_int : Integrable g₁ volume) (hg₂_int : Integrable g₂ volume)
    (M₁ : ℝ) (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ p, g₁ p ≤ M₁) :
    Integrable (invSubNormSqMulFn g₁ g₂)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let K : PauliJordan.Momentum → ℝ := fun u => if ‖u‖ < 1 then (‖u‖ ^ 2)⁻¹ else 0
  have hK_int : Integrable K volume := integrable_inv_norm_sq_ball_local
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      ((continuous_norm.pow 2).measurable.inv) measurable_const
  have hK_nn : ∀ u, 0 ≤ K u := fun u => by dsimp only [K]; split_ifs <;> positivity
  have hinner_meas : Measurable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      K (pq.1 - pq.2) * (M₁ * g₂ pq.2)) :=
    (hK_meas.comp (continuous_fst.sub continuous_snd).measurable).mul
      (measurable_const.mul (hg₂_meas.comp measurable_snd))
  have hinner_int : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      K (pq.1 - pq.2) * (M₁ * g₂ pq.2)) (volume.prod volume) := by
    rw [integrable_prod_iff' hinner_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun q => (hK_int.comp_sub_right q).mul_const (M₁ * g₂ q), ?_⟩
    have heq : (fun q : PauliJordan.Momentum => ∫ p, ‖K (p - q) * (M₁ * g₂ q)‖) =
        fun q => (∫ u : PauliJordan.Momentum, K u) * (M₁ * g₂ q) := by
      funext q
      have hpos : ∀ p, ‖K (p - q) * (M₁ * g₂ q)‖ = K (p - q) * (M₁ * g₂ q) := fun p =>
        Real.norm_of_nonneg (mul_nonneg (hK_nn _) (mul_nonneg hM₁_nn (hg₂_nn q)))
      simp_rw [hpos]
      rw [integral_mul_const, integral_sub_right_eq_self K q]
    rw [heq]
    exact (hg₂_int.const_mul M₁).const_mul (∫ u : PauliJordan.Momentum, K u)
  have houter_int : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      g₁ pq.1 * g₂ pq.2) (volume.prod volume) := hg₁_int.mul_prod hg₂_int
  have hvol_meas : Measurable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2)) :=
    (((continuous_fst.sub continuous_snd).norm.pow 2).measurable.inv).mul
      ((hg₁_meas.comp measurable_fst).mul (hg₂_meas.comp measurable_snd))
  have hvol_int : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2)) (volume.prod volume) := by
    refine (hinner_int.add houter_int).mono' hvol_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (hg₁_nn pq.1) (hg₂_nn pq.2)))]
    by_cases hlt : ‖pq.1 - pq.2‖ < 1
    · have h1 : (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2) ≤
          K (pq.1 - pq.2) * (M₁ * g₂ pq.2) := by
        simp only [K, hlt, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hM₁ pq.1) (hg₂_nn pq.2)) (inv_nonneg.mpr (sq_nonneg _))
      linarith [mul_nonneg (hg₁_nn pq.1) (hg₂_nn pq.2)]
    · push Not at hlt
      have hinv1 : (‖pq.1 - pq.2‖ ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith)
      have h1 : (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (g₁ pq.1 * g₂ pq.2) ≤ g₁ pq.1 * g₂ pq.2 :=
        mul_le_of_le_one_left (mul_nonneg (hg₁_nn pq.1) (hg₂_nn pq.2)) hinv1
      have hK0 : 0 ≤ K (pq.1 - pq.2) * (M₁ * g₂ pq.2) :=
        mul_nonneg (hK_nn _) (mul_nonneg hM₁_nn (hg₂_nn pq.2))
      linarith
  have hle : (massShellMeasure m hm).prod (massShellMeasure m hm) ≤
      (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) • (volume.prod volume) := by
    calc (massShellMeasure m hm).prod (massShellMeasure m hm)
        ≤ (ENNReal.ofReal (1 / (2 * m)) • volume).prod (ENNReal.ofReal (1 / (2 * m)) • volume) :=
          Measure.prod_mono (massShellMeasure_le_smul_volume m hm)
            (massShellMeasure_le_smul_volume m hm)
      _ = (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) • (volume.prod volume) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  exact hvol_int.of_measure_le_smul
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

private theorem waveMomentum4_continuous_local (m : ℝ) (hm : 0 < m) :
    Continuous (LinearizedEinsteinExistence.waveMomentum4 m hm) := by
  refine continuous_pi fun μ => ?_
  fin_cases μ
  · exact continuous_const.mul (onShellEnergy_contDiff m hm).continuous
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

private def traceReversedMinusIntegrandFn (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    massShellRestrictionFn m hm f pq.2 *
    Complex.exp ((∑ μ : Fin 4,
      x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
  (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 a b /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))

private theorem traceReversedMinus_integrand_integrable_local (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4) :
    Integrable (traceReversedMinusIntegrandFn m hm f x a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let g₁ : PauliJordan.Momentum → ℝ := fun p =>
    onShellEnergy m hm p ^ 2 * ‖massShellRestrictionFn m hm f p‖
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := bdd_energy_pow_mul_restriction_local m hm f 2
  have hg₁_cont : Continuous g₁ :=
    ((onShellEnergy_contDiff m hm).continuous.pow 2).mul (massShellRestrictionFn_continuous m hm f).norm
  have hg₁_int : Integrable g₁ volume := integrable_energy_pow_mul_restriction_local m hm f 2
  have hdom_base := integrable_inv_sub_norm_sq_mul_prod_local m hm g₁ g₁
    hg₁_cont.measurable hg₁_cont.measurable
    (fun p => mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _))
    (fun p => mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _))
    hg₁_int hg₁_int M₁ hM₁_nn hM₁
  let C : ℝ := 4 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2
  have hmeas : AEStronglyMeasurable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
      (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 a b /
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))) μ2 := by
    have hwc := waveMomentum4_continuous_local m hm
    have hp : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ) :=
      fun μ => ((continuous_apply μ).comp hwc).comp continuous_fst
    have hq : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) :=
      fun μ => ((continuous_apply μ).comp hwc).comp continuous_snd
    have hphase : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        ∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) := by
      have h4 : (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          ∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) =
          fun pq =>
            x 0 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 0 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 0) +
            x 1 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 1) +
            x 2 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 2 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 2) +
            x 3 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 3 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 3) := by
        funext pq; simp only [Fin.sum_univ_four]
      rw [h4]
      exact (((continuous_const.mul ((hp 0).sub (hq 0))).add
        (continuous_const.mul ((hp 1).sub (hq 1)))).add
        (continuous_const.mul ((hp 2).sub (hq 2)))).add
        (continuous_const.mul ((hp 3).sub (hq 3)))
    have hre : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re) :=
      Complex.continuous_re.comp
        ((((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
            continuous_fst).mul
          ((massShellRestrictionFn_continuous m hm f).comp continuous_snd)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp hphase).mul continuous_const)))
    have hK : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 a b) := by
      unfold LinearizedEinsteinExistence.kernelMinus
      have hlin : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_apply]
        exact ((((hp 0).mul (hq 0)).neg.add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).sub
        (continuous_const.mul (hlin.add continuous_const))
    have hD : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_apply, Pi.sub_apply]
      exact (((((hp 0).sub (hq 0)).mul ((hp 0).sub (hq 0))).neg.add
        (((hp 1).sub (hq 1)).mul ((hp 1).sub (hq 1)))).add
        (((hp 2).sub (hq 2)).mul ((hp 2).sub (hq 2)))).add
        (((hp 3).sub (hq 3)).mul ((hp 3).sub (hq 3)))
    exact (hre.measurable.mul (hK.measurable.div hD.measurable)).aestronglyMeasurable
  refine (hdom_base.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [traceReversedMinusIntegrandFn, invSubNormSqMulFn]
  rw [Real.norm_eq_abs, abs_mul, abs_div]
  have hre_le : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re| ≤
      ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hpq : pq.1 = pq.2
  · rw [hpq, sub_self, lorentzInner_apply]
    simp only [Pi.zero_apply, neg_zero, mul_zero, add_zero, abs_zero, div_zero, mul_zero]
    have h1 := onShellEnergy_pos m hm pq.2
    positivity
  · have hwp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
    have hwq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
    have hnp : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
    have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
    have hden_pos : 0 < lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_ge) (mul_nonneg hwp.le hwq.le)
    have hinv_le : (|lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)|)⁻¹ ≤
        onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 /
          ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
      rw [abs_of_pos hden_pos, inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul]
      linarith
    have hker := abs_kernelMinus_le_local m hm pq.1 pq.2 a b
    have hdiv : |LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 a b| /
        |lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
        C * (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (onShellEnergy m hm pq.1 ^ 2 * onShellEnergy m hm pq.2 ^ 2) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul hker hinv_le (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq
        (by dsimp only [C]; field_simp)
    have hmul := mul_le_mul hre_le hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    exact hmul.trans_eq (by dsimp only [g₁]; ring)

private def traceReversedPlusIntegrandFn (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
    Complex.exp ((∑ μ : Fin 4,
      x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
  (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 a b /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))

private theorem traceReversedPlus_integrand_integrable_local (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (a b : Fin 4) :
    Integrable (traceReversedPlusIntegrandFn m hm f x a b)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let g₁ : PauliJordan.Momentum → ℝ := fun p =>
    onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖
  have hg₁_int : Integrable g₁ (massShellMeasure m hm) :=
    (integrable_energy_pow_mul_restriction_local m hm f 1).congr
      (Filter.Eventually.of_forall fun p => by simp [g₁]) |>.of_measure_le_smul
      ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
  let C : ℝ := (4 * (2 * Real.pi) ^ 2) / (4 * (2 * Real.pi * m) ^ 2)
  have hmeas : AEStronglyMeasurable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp ((∑ μ : Fin 4,
          x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
      (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 a b /
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))) μ2 := by
    have hwc := waveMomentum4_continuous_local m hm
    have hp : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ) :=
      fun μ => ((continuous_apply μ).comp hwc).comp continuous_fst
    have hq : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) :=
      fun μ => ((continuous_apply μ).comp hwc).comp continuous_snd
    have hphase : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        ∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) := by
      have h4 : (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          ∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) =
          fun pq =>
            x 0 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 0 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 0) +
            x 1 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 1) +
            x 2 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 2 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 2) +
            x 3 * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 3 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 3) := by
        funext pq; simp only [Fin.sum_univ_four]
      rw [h4]
      exact (((continuous_const.mul ((hp 0).add (hq 0))).add
        (continuous_const.mul ((hp 1).add (hq 1)))).add
        (continuous_const.mul ((hp 2).add (hq 2)))).add
        (continuous_const.mul ((hp 3).add (hq 3)))
    have hre : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp ((∑ μ : Fin 4,
            x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re) :=
      Complex.continuous_re.comp
        ((((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
            continuous_fst).mul
          ((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
            continuous_snd)).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp hphase).mul continuous_const)))
    have hK : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 a b) := by
      unfold LinearizedEinsteinExistence.kernelPlus
      have hlin : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          lorentzInner (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_apply]
        exact ((((hp 0).mul (hq 0)).neg.add ((hp 1).mul (hq 1))).add
          ((hp 2).mul (hq 2))).add ((hp 3).mul (hq 3))
      exact (continuous_const.mul (((hp a).mul (hq b)).add ((hp b).mul (hq a)))).add
        (continuous_const.mul (hlin.neg.add continuous_const))
    have hD : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_apply, Pi.add_apply]
      exact (((((hp 0).add (hq 0)).mul ((hp 0).add (hq 0))).neg.add
        (((hp 1).add (hq 1)).mul ((hp 1).add (hq 1)))).add
        (((hp 2).add (hq 2)).mul ((hp 2).add (hq 2)))).add
        (((hp 3).add (hq 3)).mul ((hp 3).add (hq 3)))
    exact (hre.measurable.mul (hK.measurable.div hD.measurable)).aestronglyMeasurable
  refine ((hg₁_int.mul_prod hg₁_int).const_mul C).mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [traceReversedPlusIntegrandFn]
  rw [Real.norm_eq_abs, abs_mul, abs_div]
  have hre_le : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      Complex.exp ((∑ μ : Fin 4,
        x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re| ≤
      ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hD_le := LinearizedEinsteinExistence.momentum_sum_lorentzInner_le m hm pq.1 pq.2
  have hD_abs : 4 * (2 * Real.pi * m) ^ 2 ≤
      |lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| := by
    rw [abs_of_neg (lt_of_le_of_lt hD_le (neg_lt_zero.mpr (by positivity)))]
    linarith
  have hwp := onShellEnergy_pos m hm pq.1
  have hwq := onShellEnergy_pos m hm pq.2
  have hker := abs_kernelPlus_le_local m hm pq.1 pq.2 a b
  have hdiv : |LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 a b| /
      |lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
      C * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
    calc |LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 a b| /
          |lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)|
        ≤ (4 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) /
            (4 * (2 * Real.pi * m) ^ 2) :=
          div_le_div₀ (by positivity) hker (by positivity) hD_abs
      _ = C * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by dsimp only [C]; ring
  have hmul := mul_le_mul hre_le hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  exact hmul.trans_eq (by dsimp only [g₁]; ring)

private def areaEdgeMinusIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (y : Fin 2 → ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    massShellRestrictionFn m hm f pq.2 *
    Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) +
      y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2))) : ℝ) * Complex.I)).re *
  (areaKernelMinus m hm pq.1 pq.2 /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))

private def areaEdgePlusIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (y : Fin 2 → ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
    Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) +
      y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2))) : ℝ) * Complex.I)).re *
  (areaKernelPlus m hm pq.1 pq.2 /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))

private theorem gravitySolution_stdEdge_area_eq (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (y : Fin 2 → ℝ) :
    LinearizedEinsteinExistence.gravitySolution m hm G f
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
      LinearizedEinsteinExistence.gravitySolution m hm G f
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3 =
      16 * G *
        ((∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
            areaEdgeMinusIntegrand m hm f y pq
            ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) +
         (∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
            areaEdgePlusIntegrand m hm f y pq
            ∂((massShellMeasure m hm).prod (massShellMeasure m hm)))) := by
  unfold areaEdgeMinusIntegrand areaEdgePlusIntegrand
  let x := LinearizedAreaIdentity.stdEdgeParam 0 y
  have halg : LinearizedEinsteinExistence.gravitySolution m hm G f x 2 2 +
      LinearizedEinsteinExistence.gravitySolution m hm G f x 3 3 =
      (LinearizedEinsteinExistence.traceReversedMinus m hm G f x 0 0 -
        LinearizedEinsteinExistence.traceReversedMinus m hm G f x 1 1) +
      (LinearizedEinsteinExistence.traceReversedPlus m hm G f x 0 0 -
        LinearizedEinsteinExistence.traceReversedPlus m hm G f x 1 1) := by
    unfold LinearizedEinsteinExistence.gravitySolution traceReversed
      LinearizedEinsteinExistence.traceReversedSolution
    rw [metricTraceFlat_eq_diag]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte, Fin.reduceEq]
    ring
  rw [halg]
  have hph_m : ∀ pq : PauliJordan.Momentum × PauliJordan.Momentum,
      (∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) =
        y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) + y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2)) := by
    intro pq
    simp only [x, LinearizedAreaIdentity.stdEdgeParam, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
    have h2 : ∀ r : PauliJordan.Momentum,
        LinearizedEinsteinExistence.waveMomentum4 m hm r 2 = 2 * Real.pi * r 1 := fun _ => rfl
    have h3 : ∀ r : PauliJordan.Momentum,
        LinearizedEinsteinExistence.waveMomentum4 m hm r 3 = 2 * Real.pi * r 2 := fun _ => rfl
    rw [h2 pq.1, h2 pq.2, h3 pq.1, h3 pq.2]; ring
  have hph_p : ∀ pq : PauliJordan.Momentum × PauliJordan.Momentum,
      (∑ μ : Fin 4, x μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ +
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ)) =
        y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) + y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2)) := by
    intro pq
    simp only [x, LinearizedAreaIdentity.stdEdgeParam, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add]
    have h2 : ∀ r : PauliJordan.Momentum,
        LinearizedEinsteinExistence.waveMomentum4 m hm r 2 = 2 * Real.pi * r 1 := fun _ => rfl
    have h3 : ∀ r : PauliJordan.Momentum,
        LinearizedEinsteinExistence.waveMomentum4 m hm r 3 = 2 * Real.pi * r 2 := fun _ => rfl
    rw [h2 pq.1, h2 pq.2, h3 pq.1, h3 pq.2]; ring
  have hm_eq : LinearizedEinsteinExistence.traceReversedMinus m hm G f x 0 0 -
      LinearizedEinsteinExistence.traceReversedMinus m hm G f x 1 1 =
      16 * G * ∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          massShellRestrictionFn m hm f pq.2 *
          Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) +
            y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2))) : ℝ) * Complex.I)).re *
        (areaKernelMinus m hm pq.1 pq.2 /
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    unfold LinearizedEinsteinExistence.traceReversedMinus
    simp only [Matrix.of_apply, ← mul_sub]
    congr 1
    change (∫ pq, traceReversedMinusIntegrandFn m hm f x 0 0 pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) -
      (∫ pq, traceReversedMinusIntegrandFn m hm f x 1 1 pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) = _
    rw [← integral_sub
      (traceReversedMinus_integrand_integrable_local m hm f x 0 0)
      (traceReversedMinus_integrand_integrable_local m hm f x 1 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [traceReversedMinusIntegrandFn]
    rw [hph_m pq]
    unfold areaKernelMinus
    ring
  have hp_eq : LinearizedEinsteinExistence.traceReversedPlus m hm G f x 0 0 -
      LinearizedEinsteinExistence.traceReversedPlus m hm G f x 1 1 =
      16 * G * ∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
        ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
          Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) +
            y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2))) : ℝ) * Complex.I)).re *
        (areaKernelPlus m hm pq.1 pq.2 /
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
    unfold LinearizedEinsteinExistence.traceReversedPlus
    simp only [Matrix.of_apply, ← mul_sub]
    congr 1
    change (∫ pq, traceReversedPlusIntegrandFn m hm f x 0 0 pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) -
      (∫ pq, traceReversedPlusIntegrandFn m hm f x 1 1 pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) = _
    rw [← integral_sub
      (traceReversedPlus_integrand_integrable_local m hm f x 0 0)
      (traceReversedPlus_integrand_integrable_local m hm f x 1 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [traceReversedPlusIntegrandFn]
    rw [hph_p pq]
    unfold areaKernelPlus
    ring
  rw [hm_eq, hp_eq, ← mul_add]

private theorem gaussian_plane_fourier_re_eval {ε : ℝ} (hε : 0 < ε) (z : ℂ) (a b : ℝ) :
    ∫ y : Fin 2 → ℝ,
        Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) *
          (z * Complex.exp (((y 0 * (2 * Real.pi * a) + y 1 * (2 * Real.pi * b)) : ℝ) *
            Complex.I)).re =
      z.re * gaussKernel2 ε a b := by
  let bC : ℂ := ((Real.pi * ε : ℝ) : ℂ)
  let cC : Fin 2 → ℂ := ![((2 * Real.pi * a : ℝ) : ℂ) * Complex.I,
    ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I]
  have hbC : 0 < bC.re := by
    change 0 < Real.pi * ε
    exact mul_pos Real.pi_pos hε
  have hpoint : ∀ y : Fin 2 → ℝ,
      Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) *
        (z * Complex.exp (((y 0 * (2 * Real.pi * a) + y 1 * (2 * Real.pi * b)) : ℝ) *
          Complex.I)).re =
      (z * Complex.exp (-bC * ∑ i : Fin 2, (y i : ℂ) ^ 2 + ∑ i : Fin 2, cC i * (y i : ℂ))).re := by
    intro y
    have hexp : Complex.exp (-bC * ∑ i : Fin 2, (y i : ℂ) ^ 2 + ∑ i : Fin 2, cC i * (y i : ℂ)) =
        (Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) : ℂ) *
          Complex.exp (((y 0 * (2 * Real.pi * a) + y 1 * (2 * Real.pi * b)) : ℝ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [Fin.sum_univ_two, bC, cC, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    rw [hexp, show z * (((Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((y 0 * (2 * Real.pi * a) + y 1 * (2 * Real.pi * b)) : ℝ) * Complex.I)) =
        ((Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) : ℝ) : ℂ) *
          (z * Complex.exp (((y 0 * (2 * Real.pi * a) + y 1 * (2 * Real.pi * b)) : ℝ) * Complex.I)) by ring,
      Complex.re_ofReal_mul]
  simp_rw [hpoint]
  have hint : Integrable (fun y : Fin 2 → ℝ =>
      z * Complex.exp (-bC * ∑ i : Fin 2, (y i : ℂ) ^ 2 + ∑ i : Fin 2, cC i * (y i : ℂ))) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sum_add hbC cC).const_mul z
  have hcomm : ∫ y : Fin 2 → ℝ,
        (z * Complex.exp (-bC * ∑ i : Fin 2, (y i : ℂ) ^ 2 + ∑ i : Fin 2, cC i * (y i : ℂ))).re =
      (∫ y : Fin 2 → ℝ,
        z * Complex.exp (-bC * ∑ i : Fin 2, (y i : ℂ) ^ 2 + ∑ i : Fin 2, cC i * (y i : ℂ))).re :=
    Complex.reCLM.integral_comp_comm hint
  rw [hcomm, integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add hbC cC]
  have hcard : (Fintype.card (Fin 2) / 2 : ℂ) = 1 := by norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hpref : ((Real.pi : ℂ) / bC) ^ (Fintype.card (Fin 2) / 2 : ℂ) = ((1 / ε : ℝ) : ℂ) := by
    rw [hcard, Complex.cpow_one]
    dsimp only [bC]
    push_cast
    field_simp [hpi_ne, hε_ne]
  have hexp_arg : (∑ i : Fin 2, cC i ^ 2) / (4 * bC) =
      ((-Real.pi * (a ^ 2 + b ^ 2) / ε : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, cC, bC, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hpi_ne, hε_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hpref, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm z,
    Complex.re_ofReal_mul]
  unfold gaussKernel2
  ring

private theorem integral_momentum_sep_mul (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ q : PauliJordan.Momentum, f₀ (q 0) * f₁ (q 1) * f₂ (q 2) =
      (∫ t : ℝ, f₀ t) * (∫ t : ℝ, f₁ t) * (∫ t : ℝ, f₂ t) := by
  let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  let F : (i : Fin 3) → ℝ → ℝ := ![f₀, f₁, f₂]
  have heq : (fun q : PauliJordan.Momentum => f₀ (q 0) * f₁ (q 1) * f₂ (q 2)) =
      fun q => ∏ i : Fin 3, F i (e q i) := by
    funext q
    simp only [Fin.prod_univ_three, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rfl
  rw [heq, hmp.integral_comp e.toHomeomorph.measurableEmbedding (fun x : Fin 3 → ℝ => ∏ i : Fin 3, F i (x i)),
    integral_fintype_prod_volume_eq_prod]
  simp only [Fin.prod_univ_three, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private theorem integral_exp_neg_div_shift {ε : ℝ} (hε : 0 < ε) (a s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ∫ t : ℝ, Real.exp (-(Real.pi / ε) * (a + s * t) ^ 2) = Real.sqrt ε := by
  have hbase : ∫ t : ℝ, Real.exp (-(Real.pi / ε) * t ^ 2) = Real.sqrt ε := by
    rw [integral_gaussian (Real.pi / ε)]
    have hdiv : Real.pi / (Real.pi / ε) = ε := by
      field_simp [Real.pi_ne_zero, hε.ne']
    rw [hdiv]
  rcases hs with rfl | rfl
  · have heq : (fun t : ℝ => Real.exp (-(Real.pi / ε) * (a + 1 * t) ^ 2)) =
        fun t => Real.exp (-(Real.pi / ε) * (t + a) ^ 2) := by
      funext t; congr 2; ring
    rw [heq, integral_add_right_eq_self (fun t => Real.exp (-(Real.pi / ε) * t ^ 2)) a, hbase]
  · have heq : (fun t : ℝ => Real.exp (-(Real.pi / ε) * (a + -1 * t) ^ 2)) =
        fun t => Real.exp (-(Real.pi / ε) * (t - a) ^ 2) := by
      funext t; congr 2; ring
    rw [heq, integral_sub_right_eq_self (fun t => Real.exp (-(Real.pi / ε) * t ^ 2)) a, hbase]

private theorem integrable_gaussKernel2_sep {ε : ℝ} (hε : 0 < ε) (f₀ : ℝ → ℝ)
    (hf₀ : Integrable f₀ volume) (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
    Integrable (fun q : PauliJordan.Momentum =>
      f₀ (q 0) * gaussKernel2 ε (a + s * q 1) (b + s * q 2)) volume := by
  let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have h1d : ∀ c : ℝ, Integrable (fun t : ℝ => Real.exp (-(Real.pi / ε) * (c + s * t) ^ 2)) volume :=
    fun c => by
      have hg := integrable_exp_neg_mul_sq (div_pos Real.pi_pos hε)
      rcases hs with rfl | rfl
      · refine (hg.comp_add_right c).congr (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [Function.comp_apply]
        congr 1; ring
      · refine (hg.comp_sub_right c).congr (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [Function.comp_apply]
        congr 1; ring
  let F : Fin 3 → ℝ → ℝ := ![f₀,
    fun t => Real.exp (-(Real.pi / ε) * (a + s * t) ^ 2),
    fun t => Real.exp (-(Real.pi / ε) * (b + s * t) ^ 2)]
  have hprod : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, F i (x i)) volume :=
    Integrable.fintype_prod (f := F) fun i => by
      fin_cases i
      · exact hf₀
      · exact h1d a
      · exact h1d b
  have hcomp : Integrable ((fun x : Fin 3 → ℝ => ∏ i : Fin 3, F i (x i)) ∘ e) volume :=
    (hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hprod
  refine (hcomp.const_mul (1 / ε)).congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, Fin.prod_univ_three, F, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, gaussKernel2]
  have hexp : Real.exp (-(Real.pi / ε) * (a + s * q 1) ^ 2) *
      Real.exp (-(Real.pi / ε) * (b + s * q 2) ^ 2) =
      Real.exp (-Real.pi * ((a + s * q 1) ^ 2 + (b + s * q 2) ^ 2) / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  have hq0 : (e q) 0 = q 0 := rfl
  have hq1 : (e q) 1 = q 1 := rfl
  have hq2 : (e q) 2 = q 2 := rfl
  rw [hq0, hq1, hq2, mul_assoc, hexp]; ring

private theorem integral_gaussKernel2_sep {ε : ℝ} (hε : 0 < ε) (f₀ : ℝ → ℝ)
    (a b s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∫ q : PauliJordan.Momentum, f₀ (q 0) * gaussKernel2 ε (a + s * q 1) (b + s * q 2) =
      ∫ t : ℝ, f₀ t := by
  have heq : (fun q : PauliJordan.Momentum =>
      f₀ (q 0) * gaussKernel2 ε (a + s * q 1) (b + s * q 2)) =
      fun q => (1 / ε) * (f₀ (q 0) * Real.exp (-(Real.pi / ε) * (a + s * q 1) ^ 2) *
        Real.exp (-(Real.pi / ε) * (b + s * q 2) ^ 2)) := by
    funext q
    unfold gaussKernel2
    rw [mul_assoc (f₀ (q 0)), ← Real.exp_add]
    have harg : -(Real.pi / ε) * (a + s * q 1) ^ 2 + -(Real.pi / ε) * (b + s * q 2) ^ 2 =
        -Real.pi * ((a + s * q 1) ^ 2 + (b + s * q 2) ^ 2) / ε := by ring
    rw [harg]; ring
  rw [heq, integral_const_mul,
    integral_momentum_sep_mul f₀ (fun t => Real.exp (-(Real.pi / ε) * (a + s * t) ^ 2))
      (fun t => Real.exp (-(Real.pi / ε) * (b + s * t) ^ 2)),
    integral_exp_neg_div_shift hε a s hs, integral_exp_neg_div_shift hε b s hs]
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  calc (1 / ε) * ((∫ t : ℝ, f₀ t) * Real.sqrt ε * Real.sqrt ε)
      = (1 / ε) * (Real.sqrt ε * Real.sqrt ε) * (∫ t : ℝ, f₀ t) := by ring
    _ = (1 / ε) * ε * (∫ t : ℝ, f₀ t) := by rw [hsq]
    _ = ∫ t : ℝ, f₀ t := by field_simp [hε.ne']

private theorem integral_gaussKernel2_energy_bound (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (k : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (p : PauliJordan.Momentum), 0 < ε →
      ∫ q : PauliJordan.Momentum,
        (onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2) ∂(massShellMeasure m hm) ≤ C := by
  obtain ⟨B, hB_nn, hB⟩ := bdd_energy_pow_mul_restriction_local m hm f (k + 2)
  have hf0_int : Integrable (fun t : ℝ => (t ^ 2 + m ^ 2)⁻¹) volume := by
    have h1 := integrable_inv_one_add_sq.comp_div hm.ne'
    refine (h1.const_mul (m ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun t => ?_)
    have hm2 : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
    field_simp [hm2]
    ring
  let I₀ : ℝ := ∫ t : ℝ, (t ^ 2 + m ^ 2)⁻¹
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun t => inv_nonneg.mpr (by positivity)
  refine ⟨(1 / (2 * m)) * (B * I₀), by positivity, fun ε p hε => ?_⟩
  have hρ_meas : Measurable (fun q : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  have hρ_lt : ∀ᵐ q ∂volume,
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm q)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [massShellMeasure, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  have hdom_int : Integrable (fun q : PauliJordan.Momentum =>
      ((1 / (2 * m)) * B) * ((q 0 ^ 2 + m ^ 2)⁻¹ *
        gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2))) volume :=
    (integrable_gaussKernel2_sep hε _ hf0_int (p 1) (p 2) s hs).const_mul _
  have hmeas_lhs : AEStronglyMeasurable (fun q : PauliJordan.Momentum =>
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2))) volume := by
    have h1 : Continuous (fun q : PauliJordan.Momentum =>
        1 / (2 * onShellEnergy m hm q)) :=
      continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        (fun q => (mul_pos two_pos (onShellEnergy_pos m hm q)).ne')
    have h2 : Continuous (fun q : PauliJordan.Momentum =>
        (onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) := by
      have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have hc2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      have hgk : Continuous (fun q : PauliJordan.Momentum =>
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) :=
        continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (((continuous_const.add (continuous_const.mul hc1)).pow 2).add
            ((continuous_const.add (continuous_const.mul hc2)).pow 2))).div_const ε))
      exact (((onShellEnergy_contDiff m hm).continuous.pow k).mul
        (massShellRestrictionFn_continuous m hm f).norm).mul hgk
    exact (h1.mul h2).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun q => by
      dsimp only
      rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
      rfl)
  have hle_pt : ∀ q : PauliJordan.Momentum,
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) ≤
      ((1 / (2 * m)) * B) * ((q 0 ^ 2 + m ^ 2)⁻¹ *
        gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) := fun q => by
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
    have hgk_nn : 0 ≤ gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2) := by
      unfold gaussKernel2; positivity
    have hd_le : 1 / (2 * onShellEnergy m hm q) ≤ 1 / (2 * m) := massShellDensity_le m hm q
    have hq0_le : q 0 ^ 2 + m ^ 2 ≤ onShellEnergy m hm q ^ 2 := by
      rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    have hEk : onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖ ≤
        B * (q 0 ^ 2 + m ^ 2)⁻¹ := by
      have hpos : 0 < q 0 ^ 2 + m ^ 2 := by positivity
      have hE2 : 0 < onShellEnergy m hm q ^ 2 := sq_pos_of_pos (onShellEnergy_pos m hm q)
      have h1 := hB q
      rw [pow_add] at h1
      calc onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖
          = (onShellEnergy m hm q ^ k * onShellEnergy m hm q ^ 2 *
              ‖massShellRestrictionFn m hm f q‖) * (onShellEnergy m hm q ^ 2)⁻¹ := by
            field_simp [(onShellEnergy_pos m hm q).ne']
        _ ≤ B * (q 0 ^ 2 + m ^ 2)⁻¹ :=
            mul_le_mul h1 (inv_anti₀ hpos hq0_le) (inv_nonneg.mpr hE2.le) hB_nn
    calc (1 / (2 * onShellEnergy m hm q)) *
          ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2))
        ≤ (1 / (2 * m)) * ((B * (q 0 ^ 2 + m ^ 2)⁻¹) *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) :=
          mul_le_mul hd_le (mul_le_mul_of_nonneg_right hEk hgk_nn)
            (mul_nonneg (mul_nonneg (pow_nonneg (onShellEnergy_pos m hm q).le k) (norm_nonneg _))
              hgk_nn) (by positivity)
      _ = ((1 / (2 * m)) * B) * ((q 0 ^ 2 + m ^ 2)⁻¹ *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) := by ring
  have hlhs_int : Integrable (fun q : PauliJordan.Momentum =>
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
          gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2))) volume :=
    hdom_int.mono' hmeas_lhs (Filter.Eventually.of_forall fun q => by
      have hgk_nn : 0 ≤ gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2) := by
        unfold gaussKernel2; positivity
      have hnn : 0 ≤ (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
          ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) := by
        rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
        exact mul_nonneg (massShellDensity_pos m hm q).le
          (mul_nonneg (mul_nonneg (pow_nonneg (onShellEnergy_pos m hm q).le k) (norm_nonneg _))
            hgk_nn)
      rw [Real.norm_of_nonneg hnn]
      exact hle_pt q)
  calc ∫ q : PauliJordan.Momentum,
        (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
          ((onShellEnergy m hm q ^ k * ‖massShellRestrictionFn m hm f q‖) *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2))
      ≤ ∫ q : PauliJordan.Momentum,
          ((1 / (2 * m)) * B) * ((q 0 ^ 2 + m ^ 2)⁻¹ *
            gaussKernel2 ε (p 1 + s * q 1) (p 2 + s * q 2)) :=
        integral_mono hlhs_int hdom_int hle_pt
    _ = ((1 / (2 * m)) * B) * I₀ := by
        rw [integral_const_mul,
          integral_gaussKernel2_sep hε (fun t : ℝ => (t ^ 2 + m ^ 2)⁻¹) (p 1) (p 2) s hs]
    _ = (1 / (2 * m)) * (B * I₀) := by ring

private theorem integral_gaussKernel2_unitBall_bound (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (p : PauliJordan.Momentum) :
    ∫ q : PauliJordan.Momentum,
      (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0)
      ∂(massShellMeasure m hm) ≤ 1 / m := by
  have hρ_meas : Measurable (fun q : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  have hρ_lt : ∀ᵐ q ∂volume, ENNReal.ofReal (1 / (2 * onShellEnergy m hm q)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [massShellMeasure, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  let ind0 : ℝ → ℝ := (Set.Ioo (p 0 - 1) (p 0 + 1)).indicator (fun _ => (1 : ℝ))
  have hind0_int : Integrable ind0 volume :=
    (integrableOn_const (measure_Ioo_lt_top (a := p 0 - 1) (b := p 0 + 1)).ne).integrable_indicator
      measurableSet_Ioo
  have hind0_eval : ∫ t : ℝ, ind0 t = 2 := by
    dsimp only [ind0]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hdom_int : Integrable (fun q : PauliJordan.Momentum =>
      (1 / (2 * m)) * (ind0 (q 0) * gaussKernel2 ε (p 1 + (-1) * q 1) (p 2 + (-1) * q 2)))
      volume :=
    (integrable_gaussKernel2_sep hε ind0 hind0_int (p 1) (p 2) (-1) (Or.inr rfl)).const_mul _
  have hmeas_lhs : AEStronglyMeasurable (fun q : PauliJordan.Momentum =>
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0)) volume := by
    have h1 : Continuous (fun q : PauliJordan.Momentum => 1 / (2 * onShellEnergy m hm q)) :=
      continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        (fun q => (mul_pos two_pos (onShellEnergy_pos m hm q)).ne')
    have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hgk : Continuous (fun q : PauliJordan.Momentum =>
        gaussKernel2 ε (p 1 - q 1) (p 2 - q 2)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul (((continuous_const.sub hc1).pow 2).add
          ((continuous_const.sub hc2).pow 2))).div_const ε))
    have hite : Measurable (fun q : PauliJordan.Momentum =>
        if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0) :=
      Measurable.ite (measurableSet_lt (continuous_const.sub continuous_id).norm.measurable
        measurable_const) hgk.measurable measurable_const
    exact (h1.measurable.mul hite).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun q => by
      dsimp only
      rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
      rfl)
  have hle_pt : ∀ q : PauliJordan.Momentum,
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0) ≤
      (1 / (2 * m)) * (ind0 (q 0) * gaussKernel2 ε (p 1 + (-1) * q 1) (p 2 + (-1) * q 2)) := fun q => by
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
    have hgk_eq : gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) =
        gaussKernel2 ε (p 1 + (-1) * q 1) (p 2 + (-1) * q 2) := by congr 1 <;> ring
    have hgk_nn : 0 ≤ gaussKernel2 ε (p 1 + (-1) * q 1) (p 2 + (-1) * q 2) := by
      unfold gaussKernel2; positivity
    by_cases hlt : ‖p - q‖ < 1
    · have h0 : |p 0 - q 0| < 1 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 0) hlt
      have hmem : q 0 ∈ Set.Ioo (p 0 - 1) (p 0 + 1) := by
        rcases abs_lt.mp h0 with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
      simp only [hlt, ↓reduceIte, hgk_eq, ind0, Set.indicator_of_mem hmem, one_mul]
      exact mul_le_mul_of_nonneg_right (massShellDensity_le m hm q) hgk_nn
    · simp only [hlt, ↓reduceIte, mul_zero]
      have hind_nn : 0 ≤ ind0 (q 0) := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      exact mul_nonneg (by positivity) (mul_nonneg hind_nn hgk_nn)
  have hlhs_int : Integrable (fun q : PauliJordan.Momentum =>
      (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
        (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0)) volume :=
    hdom_int.mono' hmeas_lhs (Filter.Eventually.of_forall fun q => by
      have hnn : 0 ≤ (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
          (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0) := by
        rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
        split_ifs
        · exact mul_nonneg (massShellDensity_pos m hm q).le (by unfold gaussKernel2; positivity)
        · simp
      rw [Real.norm_of_nonneg hnn]
      exact hle_pt q)
  calc ∫ q : PauliJordan.Momentum,
        (ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))).toReal •
          (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0)
      ≤ ∫ q : PauliJordan.Momentum,
          (1 / (2 * m)) * (ind0 (q 0) * gaussKernel2 ε (p 1 + (-1) * q 1) (p 2 + (-1) * q 2)) :=
        integral_mono hlhs_int hdom_int hle_pt
    _ = (1 / (2 * m)) * 2 := by
        rw [integral_const_mul, integral_gaussKernel2_sep hε ind0 (p 1) (p 2) (-1) (Or.inr rfl),
          hind0_eval]
    _ = 1 / m := by field_simp [hm.ne']

private theorem massShellRestriction_ball_lipschitz_decay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : PauliJordan.Momentum, ‖p - q‖ < 1 →
      ‖massShellRestrictionFn m hm f p - massShellRestrictionFn m hm f q‖ ≤
        (L / (1 + ‖p‖) ^ 6) * ‖p - q‖ := by
  let S := massShellRestrictionSchwartz m hm f
  let L₀ : ℝ := max (SchwartzMap.seminorm ℝ 0 1 S) (SchwartzMap.seminorm ℝ 6 1 S)
  have hL₀_nn : 0 ≤ L₀ := le_trans (apply_nonneg _ _) (le_max_left _ _)
  refine ⟨8192 * L₀, by positivity, fun p q hpq => ?_⟩
  have hbd_fderiv : ∀ x ∈ segment ℝ q p,
      ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x‖ ≤ (8192 * L₀) / (1 + ‖p‖) ^ 6 := by
    intro x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hdist_px : ‖p - ((1 - t) • q + t • p)‖ ≤ 1 := by
      have heq : p - ((1 - t) • q + t • p) = (1 - t) • (p - q) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith)]
      calc (1 - t) * ‖p - q‖ ≤ 1 * 1 :=
            mul_le_mul (by linarith) hpq.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hpx_le : 1 + ‖p‖ ≤ 2 * (1 + ‖(1 - t) • q + t • p‖) := by
      have htri : ‖p‖ ≤ ‖(1 - t) • q + t • p‖ + ‖p - ((1 - t) • q + t • p)‖ := by
        calc ‖p‖ = ‖((1 - t) • q + t • p) + (p - ((1 - t) • q + t • p))‖ := by abel_nf
          _ ≤ ‖(1 - t) • q + t • p‖ + ‖p - ((1 - t) • q + t • p)‖ := norm_add_le _ _
      linarith [norm_nonneg ((1 - t) • q + t • p)]
    set x' := (1 - t) • q + t • p
    have hpow6 : (1 + ‖x'‖) ^ 6 ≤ 64 * (1 + ‖x'‖ ^ 6) := by
      by_cases h1 : ‖x'‖ ≤ 1
      · calc (1 + ‖x'‖) ^ 6 ≤ (1 + 1) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
          _ = 64 := by norm_num
          _ ≤ 64 * (1 + ‖x'‖ ^ 6) := by nlinarith [pow_nonneg (norm_nonneg x') 6]
      · push Not at h1
        calc (1 + ‖x'‖) ^ 6 ≤ (2 * ‖x'‖) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
          _ = 64 * ‖x'‖ ^ 6 := by ring
          _ ≤ 64 * (1 + ‖x'‖ ^ 6) := by linarith
    have hs0 : ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖ ≤ L₀ := by
      have h := SchwartzMap.le_seminorm ℝ 0 1 S x'
      rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)
    have hs6 : ‖x'‖ ^ 6 * ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖ ≤ L₀ := by
      have h := SchwartzMap.le_seminorm ℝ 6 1 S x'
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_right _ _)
    have hmul : (1 + ‖p‖) ^ 6 * ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖ ≤ 8192 * L₀ := by
      have hp6 : (1 + ‖p‖) ^ 6 ≤ 64 * (1 + ‖x'‖) ^ 6 := by
        calc (1 + ‖p‖) ^ 6 ≤ (2 * (1 + ‖x'‖)) ^ 6 := pow_le_pow_left₀ (by positivity) hpx_le 6
          _ = 64 * (1 + ‖x'‖) ^ 6 := by ring
      calc (1 + ‖p‖) ^ 6 * ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖
          ≤ (64 * (64 * (1 + ‖x'‖ ^ 6))) * ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖ :=
            mul_le_mul_of_nonneg_right (hp6.trans (mul_le_mul_of_nonneg_left hpow6 (by norm_num)))
              (norm_nonneg _)
        _ = 4096 * (‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖ +
              ‖x'‖ ^ 6 * ‖fderiv ℝ (S : PauliJordan.Momentum → ℂ) x'‖) := by ring
        _ ≤ 4096 * (L₀ + L₀) := by linarith
        _ = 8192 * L₀ := by ring
    rwa [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖p‖) ^ 6), mul_comm]
  have hmv := (convex_segment q p).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (S.smooth 1).differentiable (by decide) x) hbd_fderiv
    (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  simpa only [S, massShellRestrictionSchwartz_eq] using hmv

private def areaGaussMinusIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (ε : ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    massShellRestrictionFn m hm f pq.2).re *
  (areaKernelMinus m hm pq.1 pq.2 /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) *
  gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)

private def areaGaussPlusIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (ε : ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
    (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2)).re *
  (areaKernelPlus m hm pq.1 pq.2 /
    lorentzInner
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) *
  gaussKernel2 ε (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)

private theorem gravitySolution_regularized_area_decomp (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : Fin 2 → ℝ,
        Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) *
          (LinearizedEinsteinExistence.gravitySolution m hm G f
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
            LinearizedEinsteinExistence.gravitySolution m hm G f
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) =
      16 * G *
        ((∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
            areaGaussMinusIntegrand m hm f ε pq
            ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) +
         (∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
            areaGaussPlusIntegrand m hm f ε pq
            ∂((massShellMeasure m hm).prod (massShellMeasure m hm)))) := by
  unfold areaGaussMinusIntegrand areaGaussPlusIntegrand
  let μ2 := (massShellMeasure m hm).prod (massShellMeasure m hm)
  let w : (Fin 2 → ℝ) → ℝ := fun y => Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2))
  have hw_int : Integrable w volume := by
    have h1 := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hε)
    refine (Integrable.fintype_prod (f := fun (_ : Fin 2) (t : ℝ) =>
      Real.exp (-(Real.pi * ε) * t ^ 2)) fun _ => h1).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Fin.prod_univ_two, w, ← Real.exp_add]
    congr 1; ring
  have hw_cont : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)))
  let Fm : (Fin 2 → ℝ) → PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun y pq =>
    w y * (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      massShellRestrictionFn m hm f pq.2 *
      Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) +
        y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2))) : ℝ) * Complex.I)).re *
      (areaKernelMinus m hm pq.1 pq.2 /
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)))
  let Fp : (Fin 2 → ℝ) → PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun y pq =>
    w y * (((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
      Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) +
        y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2))) : ℝ) * Complex.I)).re *
      (areaKernelPlus m hm pq.1 pq.2 /
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)))
  have hFm_int : Integrable (Function.uncurry Fm) (volume.prod μ2) := by
    let g₁ : PauliJordan.Momentum → ℝ := fun p =>
      onShellEnergy m hm p ^ 2 * ‖massShellRestrictionFn m hm f p‖
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := bdd_energy_pow_mul_restriction_local m hm f 2
    have hg₁_cont : Continuous g₁ :=
      ((onShellEnergy_contDiff m hm).continuous.pow 2).mul
        (massShellRestrictionFn_continuous m hm f).norm
    have hdom_pq := integrable_inv_sub_norm_sq_mul_prod_local m hm g₁ g₁
      hg₁_cont.measurable hg₁_cont.measurable
      (fun p => mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _))
      (fun p => mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _))
      (integrable_energy_pow_mul_restriction_local m hm f 2)
      (integrable_energy_pow_mul_restriction_local m hm f 2) M₁ hM₁_nn hM₁
    let C : ℝ := 8 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2
    have hdom : Integrable (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
        w yp.1 * (C * ((‖yp.2.1 - yp.2.2‖ ^ 2)⁻¹ * (g₁ yp.2.1 * g₁ yp.2.2)))) (volume.prod μ2) :=
      hw_int.mul_prod (hdom_pq.const_mul C)
    have hmeas : AEStronglyMeasurable (Function.uncurry Fm) (volume.prod μ2) := by
      have hy0 : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          yp.1 0) := (continuous_apply 0).comp continuous_fst
      have hy1 : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          yp.1 1) := (continuous_apply 1).comp continuous_fst
      have hp : ∀ i : Fin 3, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) => yp.2.1 i) :=
        fun i => ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_fst).comp
          continuous_snd
      have hq : ∀ i : Fin 3, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) => yp.2.2 i) :=
        fun i => ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd).comp
          continuous_snd
      have hphase : Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            yp.1 0 * (2 * Real.pi * (yp.2.1 1 - yp.2.2 1)) +
              yp.1 1 * (2 * Real.pi * (yp.2.1 2 - yp.2.2 2))) :=
        (hy0.mul (continuous_const.mul ((hp 1).sub (hq 1)))).add
          (hy1.mul (continuous_const.mul ((hp 2).sub (hq 2))))
      have hre : Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f yp.2.1) *
              massShellRestrictionFn m hm f yp.2.2 *
              Complex.exp (((yp.1 0 * (2 * Real.pi * (yp.2.1 1 - yp.2.2 1)) +
                yp.1 1 * (2 * Real.pi * (yp.2.1 2 - yp.2.2 2))) : ℝ) * Complex.I)).re) :=
        Complex.continuous_re.comp
          ((((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
              (continuous_fst.comp continuous_snd)).mul
            ((massShellRestrictionFn_continuous m hm f).comp
              (continuous_snd.comp continuous_snd))).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp hphase).mul continuous_const)))
      have hK : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          areaKernelMinus m hm yp.2.1 yp.2.2) := by
        simp_rw [areaKernelMinus_eq]
        exact continuous_const.mul ((((hp 1).mul (hq 1)).add ((hp 2).mul (hq 2))).add continuous_const)
      have hwc := waveMomentum4_continuous_local m hm
      have hdw : ∀ μ : Fin 4, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 μ -
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2 μ) := fun μ =>
        (((continuous_apply μ).comp hwc).comp (continuous_fst.comp continuous_snd)).sub
          (((continuous_apply μ).comp hwc).comp (continuous_snd.comp continuous_snd))
      have hD : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2)) := by
        simp_rw [lorentzInner_apply, Pi.sub_apply]
        exact (((((hdw 0).mul (hdw 0)).neg.add ((hdw 1).mul (hdw 1))).add
          ((hdw 2).mul (hdw 2))).add ((hdw 3).mul (hdw 3)))
      exact ((hw_cont.comp continuous_fst).measurable.mul
        (hre.measurable.mul (hK.measurable.div hD.measurable))).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ⟨y, pq⟩ => ?_)
    dsimp only [Function.uncurry, Fm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_div]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hre_le : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        massShellRestrictionFn m hm f pq.2 *
        Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) +
          y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2))) : ℝ) * Complex.I)).re| ≤
        ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hpq : pq.1 = pq.2
    · have hD0 : lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) = 0 := by
        rw [hpq, sub_self, lorentzInner_apply]; simp
      rw [hD0, abs_zero, div_zero, mul_zero]
      have hwp := onShellEnergy_pos m hm pq.1
      have hwq := onShellEnergy_pos m hm pq.2
      dsimp only [g₁, C]
      positivity
    · have hwp : 0 < onShellEnergy m hm pq.1 := onShellEnergy_pos m hm pq.1
      have hwq : 0 < onShellEnergy m hm pq.2 := onShellEnergy_pos m hm pq.2
      have hnp : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
      have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
      have hden_pos : 0 < lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) :=
        pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_ge) (mul_nonneg hwp.le hwq.le)
      have hinv_le : (|lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)|)⁻¹ ≤
          onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 /
            ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
        rw [abs_of_pos hden_pos, inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul]
        linarith
      have hker : |areaKernelMinus m hm pq.1 pq.2| ≤
          8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 := by
        unfold areaKernelMinus
        have t := abs_sub_le (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 0 0) 0
          (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 1 1)
        rw [sub_zero, zero_sub, abs_neg] at t
        linarith [abs_kernelMinus_le_local m hm pq.1 pq.2 0 0,
          abs_kernelMinus_le_local m hm pq.1 pq.2 1 1]
      have hdiv : |areaKernelMinus m hm pq.1 pq.2| /
          |lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
          C * (‖pq.1 - pq.2‖ ^ 2)⁻¹ * (onShellEnergy m hm pq.1 ^ 2 * onShellEnergy m hm pq.2 ^ 2) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul hker hinv_le (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq
          (by dsimp only [C]; field_simp)
      exact (mul_le_mul hre_le hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _))
        (by positivity)).trans_eq (by dsimp only [g₁]; ring)
  have hFp_int : Integrable (Function.uncurry Fp) (volume.prod μ2) := by
    let g₁ : PauliJordan.Momentum → ℝ := fun p =>
      onShellEnergy m hm p * ‖massShellRestrictionFn m hm f p‖
    have hg₁_int : Integrable g₁ (massShellMeasure m hm) :=
      (integrable_energy_pow_mul_restriction_local m hm f 1).congr
        (Filter.Eventually.of_forall fun p => by simp [g₁]) |>.of_measure_le_smul
        ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
    let C : ℝ := 8 * (2 * Real.pi) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)
    have hdom : Integrable (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
        w yp.1 * (C * (g₁ yp.2.1 * g₁ yp.2.2))) (volume.prod μ2) :=
      hw_int.mul_prod ((hg₁_int.mul_prod hg₁_int).const_mul C)
    have hmeas : AEStronglyMeasurable (Function.uncurry Fp) (volume.prod μ2) := by
      have hy0 : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          yp.1 0) := (continuous_apply 0).comp continuous_fst
      have hy1 : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          yp.1 1) := (continuous_apply 1).comp continuous_fst
      have hp : ∀ i : Fin 3, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) => yp.2.1 i) :=
        fun i => ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_fst).comp
          continuous_snd
      have hq : ∀ i : Fin 3, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) => yp.2.2 i) :=
        fun i => ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd).comp
          continuous_snd
      have hphase : Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            yp.1 0 * (2 * Real.pi * (yp.2.1 1 + yp.2.2 1)) +
              yp.1 1 * (2 * Real.pi * (yp.2.1 2 + yp.2.2 2))) :=
        (hy0.mul (continuous_const.mul ((hp 1).add (hq 1)))).add
          (hy1.mul (continuous_const.mul ((hp 2).add (hq 2))))
      have hre : Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            ((starRingEnd ℂ) (massShellRestrictionFn m hm f yp.2.1) *
              (starRingEnd ℂ) (massShellRestrictionFn m hm f yp.2.2) *
              Complex.exp (((yp.1 0 * (2 * Real.pi * (yp.2.1 1 + yp.2.2 1)) +
                yp.1 1 * (2 * Real.pi * (yp.2.1 2 + yp.2.2 2))) : ℝ) * Complex.I)).re) :=
        Complex.continuous_re.comp
          ((((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
              (continuous_fst.comp continuous_snd)).mul
            ((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
              (continuous_snd.comp continuous_snd))).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp hphase).mul continuous_const)))
      have hK : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          areaKernelPlus m hm yp.2.1 yp.2.2) := by
        simp_rw [areaKernelPlus_eq]
        exact continuous_const.mul ((((hp 1).mul (hq 1)).add ((hp 2).mul (hq 2))).sub continuous_const)
      have hwc := waveMomentum4_continuous_local m hm
      have hsw : ∀ μ : Fin 4, Continuous
          (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
            LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 μ +
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2 μ) := fun μ =>
        (((continuous_apply μ).comp hwc).comp (continuous_fst.comp continuous_snd)).add
          (((continuous_apply μ).comp hwc).comp (continuous_snd.comp continuous_snd))
      have hD : Continuous (fun yp : (Fin 2 → ℝ) × (PauliJordan.Momentum × PauliJordan.Momentum) =>
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm yp.2.2)) := by
        simp_rw [lorentzInner_apply, Pi.add_apply]
        exact (((((hsw 0).mul (hsw 0)).neg.add ((hsw 1).mul (hsw 1))).add
          ((hsw 2).mul (hsw 2))).add ((hsw 3).mul (hsw 3)))
      exact ((hw_cont.comp continuous_fst).measurable.mul
        (hre.measurable.mul (hK.measurable.div hD.measurable))).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ⟨y, pq⟩ => ?_)
    dsimp only [Function.uncurry, Fp]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_div]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hre_le : |((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
        (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
        Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) +
          y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2))) : ℝ) * Complex.I)).re| ≤
        ‖massShellRestrictionFn m hm f pq.1‖ * ‖massShellRestrictionFn m hm f pq.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    have hD_le := LinearizedEinsteinExistence.momentum_sum_lorentzInner_le m hm pq.1 pq.2
    have hD_abs : 4 * (2 * Real.pi * m) ^ 2 ≤
        |lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| := by
      rw [abs_of_neg (lt_of_le_of_lt hD_le (neg_lt_zero.mpr (by positivity)))]; linarith
    have hwp := onShellEnergy_pos m hm pq.1
    have hwq := onShellEnergy_pos m hm pq.2
    have hker : |areaKernelPlus m hm pq.1 pq.2| ≤
        8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 := by
      unfold areaKernelPlus
      have t := abs_sub_le (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 0 0) 0
        (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 1 1)
      rw [sub_zero, zero_sub, abs_neg] at t
      linarith [abs_kernelPlus_le_local m hm pq.1 pq.2 0 0,
        abs_kernelPlus_le_local m hm pq.1 pq.2 1 1]
    have hdiv : |areaKernelPlus m hm pq.1 pq.2| /
        |lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
        C * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
      calc |areaKernelPlus m hm pq.1 pq.2| /
            |lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)|
          ≤ (8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) /
              (4 * (2 * Real.pi * m) ^ 2) :=
            div_le_div₀ (by positivity) hker (by positivity) hD_abs
        _ = C * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by dsimp only [C]; ring
    exact (mul_le_mul hre_le hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _))
      (by positivity)).trans_eq (by dsimp only [g₁]; ring)
  have hrewrite : (fun y : Fin 2 → ℝ =>
      w y * (LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3)) =
      fun y => 16 * G * ((∫ pq, Fm y pq ∂μ2) + (∫ pq, Fp y pq ∂μ2)) := by
    funext y
    rw [gravitySolution_stdEdge_area_eq m hm G f y]
    simp only [Fm, Fp, areaEdgeMinusIntegrand, areaEdgePlusIntegrand, integral_const_mul]
    ring
  have hFm_left : Integrable (fun y : Fin 2 → ℝ => ∫ pq, Fm y pq ∂μ2) volume :=
    hFm_int.integral_prod_left
  have hFp_left : Integrable (fun y : Fin 2 → ℝ => ∫ pq, Fp y pq ∂μ2) volume :=
    hFp_int.integral_prod_left
  rw [hrewrite, integral_const_mul, integral_add hFm_left hFp_left,
    integral_integral_swap hFm_int, integral_integral_swap hFp_int]
  congr 1
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only
    have hpull : (fun y : Fin 2 → ℝ => Fm y pq) = fun y =>
        (Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) *
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            massShellRestrictionFn m hm f pq.2 *
            Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 - pq.2 1)) +
              y 1 * (2 * Real.pi * (pq.1 2 - pq.2 2))) : ℝ) * Complex.I)).re) *
        (areaKernelMinus m hm pq.1 pq.2 /
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := funext fun y => by
      dsimp only [Fm, w]; ring
    rw [hpull, integral_mul_const, gaussian_plane_fourier_re_eval hε]
    ring
  · refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only
    have hpull : (fun y : Fin 2 → ℝ => Fp y pq) = fun y =>
        (Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) *
          ((starRingEnd ℂ) (massShellRestrictionFn m hm f pq.1) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f pq.2) *
            Complex.exp (((y 0 * (2 * Real.pi * (pq.1 1 + pq.2 1)) +
              y 1 * (2 * Real.pi * (pq.1 2 + pq.2 2))) : ℝ) * Complex.I)).re) *
        (areaKernelPlus m hm pq.1 pq.2 /
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := funext fun y => by
      dsimp only [Fp, w]; ring
    rw [hpull, integral_mul_const, gaussian_plane_fourier_re_eval hε]
    ring

private def areaCoreIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (ε : ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  if ‖pq.1 - pq.2‖ < 1 then
    ((1 / 2 : ℝ) * (‖massShellRestrictionFn m hm f pq.1‖ ^ 2 +
        ‖massShellRestrictionFn m hm f pq.2‖ ^ 2)) *
      ((2 * Real.pi) ^ 2 *
        ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) /
      lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) *
      gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
  else 0

private theorem areaCoreIntegrand_integrable (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (areaCoreIntegrand m hm f ε)
      ((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  let μ := massShellMeasure m hm
  let μ2 := μ.prod μ
  let F := massShellRestrictionFn m hm f
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := bdd_energy_pow_mul_restriction_local m hm f 0
  have hgk_nn : ∀ a b : ℝ, 0 ≤ gaussKernel2 ε a b := fun a b => by unfold gaussKernel2; positivity
  have hgk_le : ∀ a b : ℝ, gaussKernel2 ε a b ≤ 1 / ε := fun a b => by
    unfold gaussKernel2
    have h1 : Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg a, sq_nonneg b]) hε.le)
    calc (1 / ε) * Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε)
        ≤ (1 / ε) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ε := mul_one _
  have hgk_cont_m : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)) := by
    have hc1p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
    have hc1q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
    have hc2p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
    have hc2q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (((hc1p.sub hc1q).pow 2).add ((hc2p.sub hc2q).pow 2))).div_const ε))
  let gA : PauliJordan.Momentum → ℝ := fun p =>
    ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1) ^ 3)
  have hgA_cont : Continuous gA :=
    ((massShellRestrictionFn_continuous m hm f).norm.pow 2).mul
      ((onShellEnergy_contDiff m hm).continuous.mul
        (((onShellEnergy_contDiff m hm).continuous.add continuous_const).pow 3))
  have hgA_int : Integrable gA volume := by
    have h4 := integrable_energy_pow_mul_restriction_local m hm f 4
    have h1 := integrable_energy_pow_mul_restriction_local m hm f 1
    have h2 := integrable_energy_pow_mul_restriction_local m hm f 2
    have h3 := integrable_energy_pow_mul_restriction_local m hm f 3
    have hdom := (((h4.add (h3.const_mul 3)).add (h2.const_mul 3)).add h1).const_mul M₀
    refine hdom.mono' hgA_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have hwp := onShellEnergy_pos m hm p
    rw [Real.norm_of_nonneg (by positivity)]
    have hF_le : ‖F p‖ ≤ M₀ := by simpa [F] using hM₀ p
    have hsq : ‖F p‖ ^ 2 ≤ M₀ * ‖F p‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)
    calc ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1) ^ 3)
        ≤ (M₀ * ‖F p‖) * (onShellEnergy m hm p * (onShellEnergy m hm p + 1) ^ 3) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = M₀ * (onShellEnergy m hm p ^ 4 * ‖F p‖ + 3 * (onShellEnergy m hm p ^ 3 * ‖F p‖) +
            3 * (onShellEnergy m hm p ^ 2 * ‖F p‖) + onShellEnergy m hm p ^ 1 * ‖F p‖) := by ring
  let K : PauliJordan.Momentum → ℝ := fun u => if ‖u‖ < 1 then (‖u‖ ^ 2)⁻¹ else 0
  have hK_int : Integrable K volume := integrable_inv_norm_sq_ball_local
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
      ((continuous_norm.pow 2).measurable.inv) measurable_const
  have hK_nn : ∀ u, 0 ≤ K u := fun u => by dsimp only [K]; split_ifs <;> positivity
  have hpart1_vol : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      K (pq.1 - pq.2) * gA pq.1) (volume.prod volume) := by
    have hm1 : Measurable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        K (pq.1 - pq.2) * gA pq.1) :=
      (hK_meas.comp (continuous_fst.sub continuous_snd).measurable).mul
        (hgA_cont.measurable.comp measurable_fst)
    rw [integrable_prod_iff hm1.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · have heq : (fun q : PauliJordan.Momentum => K (p - q) * gA p) =
          fun q => K (-(q - p)) * gA p := funext fun q => by congr 2; abel
      have hK_neg : Integrable (fun u : PauliJordan.Momentum => K (-u)) volume := by
        have : (fun u : PauliJordan.Momentum => K (-u)) = K := funext fun u => by simp [K]
        rw [this]; exact hK_int
      rw [heq]; exact (hK_neg.comp_sub_right p).mul_const (gA p)
    · have heq : (fun p : PauliJordan.Momentum => ∫ q, ‖K (p - q) * gA p‖) =
          fun p => (∫ u : PauliJordan.Momentum, K u) * gA p := by
        funext p
        have hpos : ∀ q, ‖K (p - q) * gA p‖ = K (q - p) * gA p := fun q => by
          have hwp := onShellEnergy_pos m hm p
          rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (by positivity))]
          simp only [K, norm_sub_rev]
        simp_rw [hpos]
        rw [integral_mul_const, integral_sub_right_eq_self K p]
      rw [heq]; exact hgA_int.const_mul _
  have hpart2_vol : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      K (pq.1 - pq.2) * gA pq.2) ((volume : Measure PauliJordan.Momentum).prod volume) := by
    have hsw : MeasurePreserving Prod.swap
        ((volume : Measure PauliJordan.Momentum).prod (volume : Measure PauliJordan.Momentum))
        ((volume : Measure PauliJordan.Momentum).prod (volume : Measure PauliJordan.Momentum)) :=
      Measure.measurePreserving_swap
    refine ((hsw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hpart1_vol).congr
      (Filter.Eventually.of_forall fun pq => by simp [K, norm_sub_rev])
  have hle_m : μ2 ≤ (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) •
      (volume.prod volume) := by
    calc μ2 ≤ (ENNReal.ofReal (1 / (2 * m)) • volume).prod (ENNReal.ofReal (1 / (2 * m)) • volume) :=
          Measure.prod_mono (massShellMeasure_le_smul_volume m hm)
            (massShellMeasure_le_smul_volume m hm)
      _ = (ENNReal.ofReal (1 / (2 * m)) * ENNReal.ofReal (1 / (2 * m))) • (volume.prod volume) := by
          rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hdom_core : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      ((1 / ε) * (2 / m ^ 2)) * (K (pq.1 - pq.2) * gA pq.1 + K (pq.1 - pq.2) * gA pq.2)) μ2 :=
    ((hpart1_vol.add hpart2_vol).const_mul _).of_measure_le_smul
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle_m
  have hcore_meas : AEStronglyMeasurable (areaCoreIntegrand m hm f ε) μ2 := by
    have hp1 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
    have hq1 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
    have hp2 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
    have hq2 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
    have hA : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        (1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) :=
      continuous_const.mul ((((massShellRestrictionFn_continuous m hm f).norm.pow 2).comp
          continuous_fst).add
        (((massShellRestrictionFn_continuous m hm f).norm.pow 2).comp continuous_snd))
    have hB : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        (2 * Real.pi) ^ 2 *
          ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) :=
      continuous_const.mul ((continuous_const.mul
        ((((hp1.pow 2).add (hq1.pow 2)).add (hp2.pow 2)).add (hq2.pow 2))).add continuous_const)
    have hwc := waveMomentum4_continuous_local m hm
    have hdw : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) := fun μ =>
      (((continuous_apply μ).comp hwc).comp continuous_fst).sub
        (((continuous_apply μ).comp hwc).comp continuous_snd)
    have hD : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
      simp_rw [lorentzInner_apply, Pi.sub_apply]
      exact (((((hdw 0).mul (hdw 0)).neg.add ((hdw 1).mul (hdw 1))).add
        ((hdw 2).mul (hdw 2))).add ((hdw 3).mul (hdw 3)))
    exact (Measurable.ite (measurableSet_lt (continuous_fst.sub continuous_snd).norm.measurable
      measurable_const)
      ((((hA.mul hB).measurable.div hD.measurable)).mul hgk_cont_m.measurable)
      measurable_const).aestronglyMeasurable
  refine hdom_core.mono' hcore_meas (Filter.Eventually.of_forall fun pq => ?_)
  dsimp only [areaCoreIntegrand]
  split_ifs with hlt
  · by_cases hpq : pq.1 = pq.2
    · rw [hpq, sub_self, lorentzInner_apply]
      simp only [Pi.zero_apply, neg_zero, mul_zero, add_zero, div_zero, zero_mul, norm_zero]
      have := onShellEnergy_pos m hm pq.2
      have := hK_nn 0
      positivity
    · have hwp := onShellEnergy_pos m hm pq.1
      have hwq := onShellEnergy_pos m hm pq.2
      have hnp : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
      have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
      have hden_pos : 0 < lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) :=
        pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_ge) (mul_nonneg hwp.le hwq.le)
      rw [Real.norm_of_nonneg (by have := hgk_nn (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2); positivity)]
      have hEq_le : onShellEnergy m hm pq.2 ≤ onShellEnergy m hm pq.1 + 1 := by
        have htri : ‖pq.2‖ ≤ ‖pq.1‖ + 1 := by
          have h' : ‖pq.2‖ ≤ ‖pq.1‖ + ‖pq.1 - pq.2‖ := by
            calc ‖pq.2‖ = ‖pq.1 - (pq.1 - pq.2)‖ := by abel_nf
              _ ≤ ‖pq.1‖ + ‖pq.1 - pq.2‖ := norm_sub_le _ _
          linarith
        have hp_le_E : ‖pq.1‖ ≤ onShellEnergy m hm pq.1 := by
          have hsq : ‖pq.1‖ ^ 2 ≤ onShellEnergy m hm pq.1 ^ 2 := by
            rw [onShellEnergy_sq]; linarith [sq_nonneg m]
          nlinarith [norm_nonneg pq.1]
        have hsq : onShellEnergy m hm pq.2 ^ 2 ≤ (onShellEnergy m hm pq.1 + 1) ^ 2 := by
          rw [onShellEnergy_sq]
          nlinarith [onShellEnergy_sq m hm pq.1, norm_nonneg pq.1, norm_nonneg pq.2]
        nlinarith
      have hEp_le : onShellEnergy m hm pq.1 ≤ onShellEnergy m hm pq.2 + 1 := by
        have htri : ‖pq.1‖ ≤ ‖pq.2‖ + 1 := by
          have h' : ‖pq.1‖ ≤ ‖pq.2‖ + ‖pq.1 - pq.2‖ := by
            calc ‖pq.1‖ = ‖pq.2 + (pq.1 - pq.2)‖ := by abel_nf
              _ ≤ ‖pq.2‖ + ‖pq.1 - pq.2‖ := norm_add_le _ _
          linarith
        have hq_le_E : ‖pq.2‖ ≤ onShellEnergy m hm pq.2 := by
          have hsq : ‖pq.2‖ ^ 2 ≤ onShellEnergy m hm pq.2 ^ 2 := by
            rw [onShellEnergy_sq]; linarith [sq_nonneg m]
          nlinarith [norm_nonneg pq.2]
        have hsq : onShellEnergy m hm pq.1 ^ 2 ≤ (onShellEnergy m hm pq.2 + 1) ^ 2 := by
          rw [onShellEnergy_sq]
          nlinarith [onShellEnergy_sq m hm pq.2, norm_nonneg pq.1, norm_nonneg pq.2]
        nlinarith
      have hB_le : (1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2 ≤
          onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2 := by
        have h1 : pq.1 1 ^ 2 + pq.1 2 ^ 2 + m ^ 2 ≤ onShellEnergy m hm pq.1 ^ 2 := by
          rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (pq.1 0)]
        have h2 : pq.2 1 ^ 2 + pq.2 2 ^ 2 + m ^ 2 ≤ onShellEnergy m hm pq.2 ^ 2 := by
          rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (pq.2 0)]
        linarith [sq_nonneg (onShellEnergy m hm pq.1), sq_nonneg (onShellEnergy m hm pq.2)]
      have hB_p : onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2 ≤
          2 * (onShellEnergy m hm pq.1 + 1) ^ 2 := by nlinarith
      have hB_q : onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2 ≤
          2 * (onShellEnergy m hm pq.2 + 1) ^ 2 := by nlinarith
      have hinv_le : (lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2))⁻¹ ≤
          onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 /
            ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul]; linarith
      have hAB_le : ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
          ((2 * Real.pi) ^ 2 *
            ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) *
          (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤
          2 * (2 * Real.pi) ^ 2 * (gA pq.1 + gA pq.2) := by
        have ht1 : (1 / 2 : ℝ) * ‖F pq.1‖ ^ 2 *
            (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
            (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤ gA pq.1 := by
          dsimp only [gA]
          have hprod : (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
              onShellEnergy m hm pq.2 ≤ 2 * (onShellEnergy m hm pq.1 + 1) ^ 3 := by
            calc (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) * onShellEnergy m hm pq.2
                ≤ (2 * (onShellEnergy m hm pq.1 + 1) ^ 2) * (onShellEnergy m hm pq.1 + 1) :=
                  mul_le_mul hB_p hEq_le hwq.le (by positivity)
              _ = 2 * (onShellEnergy m hm pq.1 + 1) ^ 3 := by ring
          calc (1 / 2 : ℝ) * ‖F pq.1‖ ^ 2 *
                (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)
              = (1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 * onShellEnergy m hm pq.1) *
                  ((onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                    onShellEnergy m hm pq.2) := by ring
            _ ≤ (1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 * onShellEnergy m hm pq.1) *
                  (2 * (onShellEnergy m hm pq.1 + 1) ^ 3) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1) ^ 3) := by ring
        have ht2 : (1 / 2 : ℝ) * ‖F pq.2‖ ^ 2 *
            (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
            (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤ gA pq.2 := by
          dsimp only [gA]
          have hprod : (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
              onShellEnergy m hm pq.1 ≤ 2 * (onShellEnergy m hm pq.2 + 1) ^ 3 := by
            calc (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) * onShellEnergy m hm pq.1
                ≤ (2 * (onShellEnergy m hm pq.2 + 1) ^ 2) * (onShellEnergy m hm pq.2 + 1) :=
                  mul_le_mul hB_q hEp_le hwp.le (by positivity)
              _ = 2 * (onShellEnergy m hm pq.2 + 1) ^ 3 := by ring
          calc (1 / 2 : ℝ) * ‖F pq.2‖ ^ 2 *
                (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)
              = (1 / 2 : ℝ) * (‖F pq.2‖ ^ 2 * onShellEnergy m hm pq.2) *
                  ((onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                    onShellEnergy m hm pq.1) := by ring
            _ ≤ (1 / 2 : ℝ) * (‖F pq.2‖ ^ 2 * onShellEnergy m hm pq.2) *
                  (2 * (onShellEnergy m hm pq.2 + 1) ^ 3) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1) ^ 3) := by ring
        have hsum_le : ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
            ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2) *
            (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤ gA pq.1 + gA pq.2 := by
          calc ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)
              ≤ ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
                (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hB_le (by positivity)) (by positivity)
            _ = (1 / 2 : ℝ) * ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                  (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) +
                (1 / 2 : ℝ) * ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.1 ^ 2 + onShellEnergy m hm pq.2 ^ 2) *
                  (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by ring
            _ ≤ gA pq.1 + gA pq.2 := add_le_add ht1 ht2
        have h2le : gA pq.1 + gA pq.2 ≤ 2 * (gA pq.1 + gA pq.2) := by
          have : 0 ≤ gA pq.1 := by dsimp only [gA]; positivity
          have : 0 ≤ gA pq.2 := by dsimp only [gA]; positivity
          linarith
        calc ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
              ((2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) *
              (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)
            = (2 * Real.pi) ^ 2 * (((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)) := by ring
          _ ≤ (2 * Real.pi) ^ 2 * (2 * (gA pq.1 + gA pq.2)) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans h2le) (by positivity)
          _ = 2 * (2 * Real.pi) ^ 2 * (gA pq.1 + gA pq.2) := by ring
      calc ((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
            ((2 * Real.pi) ^ 2 *
              ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) /
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
          ≤ (((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
              ((2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) *
              (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 /
                ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2))) * (1 / ε) := by
            rw [div_eq_mul_inv]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hinv_le (by positivity))
              (hgk_le _ _) (hgk_nn _ _) (by positivity)
        _ = (((1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)) *
              ((2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)) *
              (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)) *
              ((1 / ε) / ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2)) := by ring
        _ ≤ (2 * (2 * Real.pi) ^ 2 * (gA pq.1 + gA pq.2)) *
              ((1 / ε) / ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right hAB_le (by positivity)
        _ = 1 / ε * (2 / m ^ 2) * (K (pq.1 - pq.2) * gA pq.1 + K (pq.1 - pq.2) * gA pq.2) := by
            simp only [K, hlt, ↓reduceIte]
            field_simp [Real.pi_ne_zero, hm.ne', hε.ne', hnp.ne']
  · rw [norm_zero]
    have h1 := onShellEnergy_pos m hm pq.1; have h2 := onShellEnergy_pos m hm pq.2
    have := hK_nn (pq.1 - pq.2)
    have : 0 ≤ gA pq.1 := by dsimp only [gA]; positivity
    have : 0 ≤ gA pq.2 := by dsimp only [gA]; positivity
    positivity

private theorem gravitySolution_plus_area_uniform_bound (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ {ε : ℝ}, 0 < ε →
      |∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
        areaGaussPlusIntegrand m hm f ε pq
        ∂((massShellMeasure m hm).prod (massShellMeasure m hm))| ≤ C_p := by
  unfold areaGaussPlusIntegrand
  let μ := massShellMeasure m hm
  let μ2 := μ.prod μ
  let F := massShellRestrictionFn m hm f
  obtain ⟨Cp_q, hCp_q_nn, hCp_q⟩ := integral_gaussKernel2_energy_bound m hm f 1 1 (Or.inl rfl)
  have hE1_int : Integrable (fun p : PauliJordan.Momentum => onShellEnergy m hm p * ‖F p‖) μ :=
    (integrable_energy_pow_mul_restriction_local m hm f 1).congr
      (Filter.Eventually.of_forall fun p => by simp [F]) |>.of_measure_le_smul
      ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
  let Cp_const : ℝ := 8 * (2 * Real.pi) ^ 2 / (4 * (2 * Real.pi * m) ^ 2)
  let I_E1 : ℝ := ∫ p, onShellEnergy m hm p * ‖F p‖ ∂μ
  have hI_E1_nn : 0 ≤ I_E1 :=
    integral_nonneg fun p => mul_nonneg (onShellEnergy_pos m hm p).le (norm_nonneg _)
  refine ⟨Cp_const * I_E1 * Cp_q, by positivity, fun {ε} hε => ?_⟩
  have hgk_le : ∀ a b : ℝ, gaussKernel2 ε a b ≤ 1 / ε := fun a b => by
    unfold gaussKernel2
    have h1 : Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg a, sq_nonneg b]) hε.le)
    calc (1 / ε) * Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε)
        ≤ (1 / ε) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ε := mul_one _
  have hgk_nn : ∀ a b : ℝ, 0 ≤ gaussKernel2 ε a b := fun a b => by unfold gaussKernel2; positivity
  let hp_dom : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    Cp_const * ((onShellEnergy m hm pq.1 * ‖F pq.1‖) *
      ((onShellEnergy m hm pq.2 * ‖F pq.2‖) * gaussKernel2 ε (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)))
  have hdom_int : Integrable hp_dom μ2 := by
    have hprod : Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
        (Cp_const * (1 / ε)) * ((onShellEnergy m hm pq.1 * ‖F pq.1‖) *
          (onShellEnergy m hm pq.2 * ‖F pq.2‖))) μ2 :=
      (hE1_int.mul_prod hE1_int).const_mul _
    have hcont : Continuous hp_dom := by
      have hc1p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
      have hc1q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
      have hc2p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
      have hc2q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
      have hgk : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          gaussKernel2 ε (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)) :=
        continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul (((hc1p.add hc1q).pow 2).add ((hc2p.add hc2q).pow 2))).div_const ε))
      exact continuous_const.mul ((((onShellEnergy_contDiff m hm).continuous.comp continuous_fst).mul
        ((massShellRestrictionFn_continuous m hm f).norm.comp continuous_fst)).mul
        ((((onShellEnergy_contDiff m hm).continuous.comp continuous_snd).mul
          ((massShellRestrictionFn_continuous m hm f).norm.comp continuous_snd)).mul hgk))
    refine hprod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun pq => ?_)
    have hnn : 0 ≤ hp_dom pq := by
      dsimp only [hp_dom]
      have := onShellEnergy_pos m hm pq.1; have := onShellEnergy_pos m hm pq.2
      have := hgk_nn (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)
      positivity
    rw [Real.norm_of_nonneg hnn]
    dsimp only [hp_dom]
    have := onShellEnergy_pos m hm pq.1; have := onShellEnergy_pos m hm pq.2
    calc Cp_const * (onShellEnergy m hm pq.1 * ‖F pq.1‖ *
          (onShellEnergy m hm pq.2 * ‖F pq.2‖ * gaussKernel2 ε (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)))
        ≤ Cp_const * (onShellEnergy m hm pq.1 * ‖F pq.1‖ *
          (onShellEnergy m hm pq.2 * ‖F pq.2‖ * (1 / ε))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hgk_le _ _) (by positivity)) (by positivity)) (by positivity)
      _ = (Cp_const * (1 / ε)) * (onShellEnergy m hm pq.1 * ‖F pq.1‖ *
            (onShellEnergy m hm pq.2 * ‖F pq.2‖)) := by ring
  have hfp_le : ∀ pq : PauliJordan.Momentum × PauliJordan.Momentum,
      ‖((starRingEnd ℂ) (F pq.1) * (starRingEnd ℂ) (F pq.2)).re *
        (areaKernelPlus m hm pq.1 pq.2 /
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) *
        gaussKernel2 ε (pq.1 1 + pq.2 1) (pq.1 2 + pq.2 2)‖ ≤ hp_dom pq := fun pq => by
    dsimp only [hp_dom]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (hgk_nn _ _)]
    have hwp := onShellEnergy_pos m hm pq.1
    have hwq := onShellEnergy_pos m hm pq.2
    have hre : |((starRingEnd ℂ) (F pq.1) * (starRingEnd ℂ) (F pq.2)).re| ≤ ‖F pq.1‖ * ‖F pq.2‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hD_le := LinearizedEinsteinExistence.momentum_sum_lorentzInner_le m hm pq.1 pq.2
    have hD_abs : 4 * (2 * Real.pi * m) ^ 2 ≤
        |lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| := by
      rw [abs_of_neg (lt_of_le_of_lt hD_le (neg_lt_zero.mpr (by positivity)))]; linarith
    have hker : |areaKernelPlus m hm pq.1 pq.2| ≤
        8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 := by
      unfold areaKernelPlus
      have t := abs_sub_le (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 0 0) 0
        (LinearizedEinsteinExistence.kernelPlus m hm pq.1 pq.2 1 1)
      rw [sub_zero, zero_sub, abs_neg] at t
      linarith [abs_kernelPlus_le_local m hm pq.1 pq.2 0 0,
        abs_kernelPlus_le_local m hm pq.1 pq.2 1 1]
    have hdiv : |areaKernelPlus m hm pq.1 pq.2| /
        |lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 +
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
        Cp_const * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
      calc |areaKernelPlus m hm pq.1 pq.2| / _
          ≤ (8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) /
              (4 * (2 * Real.pi * m) ^ 2) :=
            div_le_div₀ (by positivity) hker (by positivity) hD_abs
        _ = Cp_const * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
            dsimp only [Cp_const]; ring
    have h1 := mul_le_mul hre hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (hgk_nn _ _)).trans_eq (by ring)
  have hnorm := norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall hfp_le)
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  rw [integral_prod _ hdom_int]
  have hinner : ∀ p : PauliJordan.Momentum,
      ∫ q, hp_dom (p, q) ∂μ ≤ Cp_const * Cp_q * (onShellEnergy m hm p * ‖F p‖) := fun p => by
    dsimp only [hp_dom]
    rw [integral_const_mul, integral_const_mul]
    have h1 := hCp_q ε p hε
    have h1' : ∫ q, onShellEnergy m hm q * ‖F q‖ *
        gaussKernel2 ε (p 1 + q 1) (p 2 + q 2) ∂μ ≤ Cp_q := by
      simpa only [pow_one, one_mul, F] using h1
    calc Cp_const * (onShellEnergy m hm p * ‖F p‖ *
          ∫ q, onShellEnergy m hm q * ‖F q‖ * gaussKernel2 ε (p 1 + q 1) (p 2 + q 2) ∂μ)
        ≤ Cp_const * (onShellEnergy m hm p * ‖F p‖ * Cp_q) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1' (mul_nonneg (onShellEnergy_pos m hm p).le (norm_nonneg _)))
            (by positivity)
      _ = Cp_const * Cp_q * (onShellEnergy m hm p * ‖F p‖) := by ring
  calc ∫ p, ∫ q, hp_dom (p, q) ∂μ ∂μ
      ≤ ∫ p, Cp_const * Cp_q * (onShellEnergy m hm p * ‖F p‖) ∂μ :=
        integral_mono hdom_int.integral_prod_left (hE1_int.const_mul _) hinner
    _ = Cp_const * I_E1 * Cp_q := by rw [integral_const_mul]; dsimp only [I_E1]; ring

private theorem integral_unitBall_gaussKernel2_bound (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (H : PauliJordan.Momentum → ℝ)
    (hH_meas : Measurable H) (hH_nn : ∀ p, 0 ≤ H p)
    (hH_int : Integrable H (massShellMeasure m hm)) :
    Integrable (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      if ‖pq.1 - pq.2‖ < 1 then H pq.1 * gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
      else 0) ((massShellMeasure m hm).prod (massShellMeasure m hm)) ∧
    ∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
      (if ‖pq.1 - pq.2‖ < 1 then H pq.1 * gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
      else 0) ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) ≤
      (∫ p, H p ∂(massShellMeasure m hm)) * (1 / m) := by
  let μ := massShellMeasure m hm
  let μ2 := μ.prod μ
  have hgk_le : ∀ a b : ℝ, gaussKernel2 ε a b ≤ 1 / ε := fun a b => by
    unfold gaussKernel2
    have h1 : Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg a, sq_nonneg b]) hε.le)
    calc (1 / ε) * Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε)
        ≤ (1 / ε) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ε := mul_one _
  have hgk_nn : ∀ a b : ℝ, 0 ≤ gaussKernel2 ε a b := fun a b => by unfold gaussKernel2; positivity
  have hgk_cont_m : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)) := by
    have hc1p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
    have hc1q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
    have hc2p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
    have hc2q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (((hc1p.sub hc1q).pow 2).add ((hc2p.sub hc2q).pow 2))).div_const ε))
  let G_fun : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if ‖pq.1 - pq.2‖ < 1 then H pq.1 * gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) else 0
  have hG_meas : Measurable G_fun :=
    Measurable.ite (measurableSet_lt (continuous_fst.sub continuous_snd).norm.measurable measurable_const)
      ((hH_meas.comp measurable_fst).mul hgk_cont_m.measurable) measurable_const
  have hG_nn : ∀ pq, 0 ≤ G_fun pq := fun pq => by
    dsimp only [G_fun]; split_ifs
    · exact mul_nonneg (hH_nn pq.1) (hgk_nn _ _)
    · exact le_rfl
  have hslice_int : ∀ p, Integrable (fun q => G_fun (p, q)) μ := fun p => by
    have hball_fin : μ (Metric.ball p 1) < ⊤ := by
      calc μ (Metric.ball p 1)
          ≤ (ENNReal.ofReal (1 / (2 * m)) • (volume : Measure PauliJordan.Momentum))
              (Metric.ball p 1) :=
            massShellMeasure_le_smul_volume m hm _
        _ = ENNReal.ofReal (1 / (2 * m)) * volume (Metric.ball p 1) := rfl
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    have hball_int : Integrable (fun q : PauliJordan.Momentum =>
        if ‖p - q‖ < 1 then H p * (1 / ε) else 0) μ := by
      have h1 : IntegrableOn (fun _ : PauliJordan.Momentum => H p * (1 / ε))
          (Metric.ball p 1) μ :=
        integrableOn_const hball_fin.ne
      refine ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 h1).congr
        (Filter.Eventually.of_forall fun q => ?_)
      by_cases hlt : ‖p - q‖ < 1
      · have hmem : q ∈ Metric.ball p 1 := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt
        simp [hlt, Set.indicator_of_mem hmem]
      · have hmem : q ∉ Metric.ball p 1 := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt
        simp [hlt, Set.indicator_of_notMem hmem]
    refine hball_int.mono' (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hG_nn (p, q))]
    dsimp only [G_fun]; split_ifs
    · exact mul_le_mul_of_nonneg_left (hgk_le _ _) (hH_nn p)
    · exact le_rfl
  have hslice_bd : ∀ p, ∫ q, G_fun (p, q) ∂μ ≤ H p * (1 / m) := fun p => by
    have heq : (fun q => G_fun (p, q)) =
        fun q => H p * (if ‖p - q‖ < 1 then gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) else 0) := by
      funext q; dsimp only [G_fun]; split_ifs <;> ring
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_gaussKernel2_unitBall_bound m hm hε p) (hH_nn p)
  have hG_int : Integrable G_fun μ2 := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hslice_int, ?_⟩
    have hnorm_eq : (fun p => ∫ q, ‖G_fun (p, q)‖ ∂μ) = fun p => ∫ q, G_fun (p, q) ∂μ := by
      funext p; refine integral_congr_ae (Filter.Eventually.of_forall fun q =>
        Real.norm_of_nonneg (hG_nn (p, q)))
    rw [hnorm_eq]
    refine (hH_int.mul_const (1 / m)).mono'
      (hG_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun q => hG_nn (p, q))]
    exact hslice_bd p
  refine ⟨hG_int, ?_⟩
  rw [integral_prod _ hG_int]
  calc ∫ p, ∫ q, G_fun (p, q) ∂μ ∂μ
      ≤ ∫ p, H p * (1 / m) ∂μ := integral_mono hG_int.integral_prod_left (hH_int.mul_const _) hslice_bd
    _ = (∫ p, H p ∂μ) * (1 / m) := integral_mul_const _ _

private def areaErrorUpperIntegrand (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (L ε : ℝ)
    (pq : PauliJordan.Momentum × PauliJordan.Momentum) : ℝ :=
  (if 1 ≤ ‖pq.1 - pq.2‖ then
      (8 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2) *
        ((onShellEnergy m hm pq.1 ^ 2 * ‖massShellRestrictionFn m hm f pq.1‖) *
          ((onShellEnergy m hm pq.2 ^ 2 * ‖massShellRestrictionFn m hm f pq.2‖) *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)))
    else 0) +
   (if ‖pq.1 - pq.2‖ < 1 then
      (1 / (2 * m ^ 2)) *
        (‖massShellRestrictionFn m hm f pq.1‖ ^ 2 *
          (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) *
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0) +
   (if ‖pq.1 - pq.2‖ < 1 then
      (1 / (2 * m ^ 2)) *
        (‖massShellRestrictionFn m hm f pq.2‖ ^ 2 *
          (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) *
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0) +
   (if ‖pq.1 - pq.2‖ < 1 then
      ((2 + m) ^ 4 * L ^ 2 / m ^ 2) * ((1 + ‖pq.1‖) ^ 6)⁻¹ *
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0)

private theorem gravitySolution_minus_ptwise_error_bound (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) {L : ℝ}
    (hL : ∀ p q : PauliJordan.Momentum, ‖p - q‖ < 1 →
      ‖massShellRestrictionFn m hm f p - massShellRestrictionFn m hm f q‖ ≤
        (L / (1 + ‖p‖) ^ 6) * ‖p - q‖)
    {ε : ℝ} (hε : 0 < ε) (pq : PauliJordan.Momentum × PauliJordan.Momentum) :
    areaCoreIntegrand m hm f ε pq - areaErrorUpperIntegrand m hm f L ε pq ≤
      areaGaussMinusIntegrand m hm f ε pq := by
  unfold areaErrorUpperIntegrand areaGaussMinusIntegrand
  let F := massShellRestrictionFn m hm f
  let Co_const : ℝ := 8 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2
  let C_dK : ℝ := 1 / (2 * m ^ 2)
  let C_dF : ℝ := (2 + m) ^ 4 * L ^ 2 / m ^ 2
  have hgk_nn : ∀ a b : ℝ, 0 ≤ gaussKernel2 ε a b := fun a b => by unfold gaussKernel2; positivity
  by_cases hlt : ‖pq.1 - pq.2‖ < 1
  · have hnotge : ¬ (1 ≤ ‖pq.1 - pq.2‖) := not_le.mpr hlt
    simp only [areaCoreIntegrand, hlt, hnotge, ↓reduceIte, zero_add]
    by_cases hpq : pq.1 = pq.2
    · have hD0 : lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) = 0 := by
        rw [hpq, sub_self, lorentzInner_apply]; simp
      simp only [hD0, div_zero, zero_mul, mul_zero]
      have hwp := onShellEnergy_pos m hm pq.1
      have hwq := onShellEnergy_pos m hm pq.2
      have hg := hgk_nn (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
      have hsum_nn : 0 ≤
          (1 / (2 * m ^ 2)) * (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) +
          (1 / (2 * m ^ 2)) * (‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) +
          ((2 + m) ^ 4 * L ^ 2 / m ^ 2) * ((1 + ‖pq.1‖) ^ 6)⁻¹ *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) := by positivity
      linarith
    · have hwp := onShellEnergy_pos m hm pq.1
      have hwq := onShellEnergy_pos m hm pq.2
      have hnp : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
      have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
      let D := lorentzInner
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
        (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
      have hD_pos : 0 < D :=
        pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_ge) (mul_nonneg hwp.le hwq.le)
      let A := (1 / 2 : ℝ) * (‖F pq.1‖ ^ 2 + ‖F pq.2‖ ^ 2)
      let dF := (1 / 2 : ℝ) * ‖F pq.1 - F pq.2‖ ^ 2
      let B := (2 * Real.pi) ^ 2 *
        ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)
      let dK := (2 * Real.pi) ^ 2 * ((1 / 2 : ℝ) * ((pq.1 1 - pq.2 1) ^ 2 + (pq.1 2 - pq.2 2) ^ 2))
      have hre_id : ((starRingEnd ℂ) (F pq.1) * F pq.2).re = A - dF := by
        dsimp only [A, dF]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
          Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      have hK_id : areaKernelMinus m hm pq.1 pq.2 = B - dK := by
        rw [areaKernelMinus_eq]; dsimp only [B, dK]; ring
      have hN_ge : A * B - A * dK - B * dF ≤ ((starRingEnd ℂ) (F pq.1) * F pq.2).re *
          areaKernelMinus m hm pq.1 pq.2 := by
        rw [hre_id, hK_id]
        nlinarith [mul_nonneg (by dsimp only [dF]; positivity : 0 ≤ dF)
          (by dsimp only [dK]; positivity : 0 ≤ dK)]
      have hEq_le : onShellEnergy m hm pq.2 ≤ onShellEnergy m hm pq.1 + 1 := by
        have h' : ‖pq.2‖ ≤ ‖pq.1‖ + ‖pq.1 - pq.2‖ := by
          calc ‖pq.2‖ = ‖pq.1 - (pq.1 - pq.2)‖ := by abel_nf
            _ ≤ ‖pq.1‖ + ‖pq.1 - pq.2‖ := norm_sub_le _ _
        have hpE : ‖pq.1‖ ≤ onShellEnergy m hm pq.1 := by
          have hsq : ‖pq.1‖ ^ 2 ≤ onShellEnergy m hm pq.1 ^ 2 := by
            rw [onShellEnergy_sq]; linarith [sq_nonneg m]
          nlinarith [norm_nonneg pq.1]
        have hpE2 : ‖pq.1‖ ^ 2 + m ^ 2 = onShellEnergy m hm pq.1 ^ 2 := (onShellEnergy_sq m hm pq.1).symm
        have hsq : onShellEnergy m hm pq.2 ^ 2 ≤ (onShellEnergy m hm pq.1 + 1) ^ 2 := by
          rw [onShellEnergy_sq]; nlinarith [norm_nonneg pq.1, norm_nonneg pq.2]
        nlinarith
      have hEp_le : onShellEnergy m hm pq.1 ≤ onShellEnergy m hm pq.2 + 1 := by
        have h' : ‖pq.1‖ ≤ ‖pq.2‖ + ‖pq.1 - pq.2‖ := by
          calc ‖pq.1‖ = ‖pq.2 + (pq.1 - pq.2)‖ := by abel_nf
            _ ≤ ‖pq.2‖ + ‖pq.1 - pq.2‖ := norm_add_le _ _
        have hqE : ‖pq.2‖ ≤ onShellEnergy m hm pq.2 := by
          have hsq : ‖pq.2‖ ^ 2 ≤ onShellEnergy m hm pq.2 ^ 2 := by
            rw [onShellEnergy_sq]; linarith [sq_nonneg m]
          nlinarith [norm_nonneg pq.2]
        have hqE2 : ‖pq.2‖ ^ 2 + m ^ 2 = onShellEnergy m hm pq.2 ^ 2 := (onShellEnergy_sq m hm pq.2).symm
        have hsq : onShellEnergy m hm pq.1 ^ 2 ≤ (onShellEnergy m hm pq.2 + 1) ^ 2 := by
          rw [onShellEnergy_sq]; nlinarith [norm_nonneg pq.1, norm_nonneg pq.2]
        nlinarith
      have hdK_le : dK / D ≤ (1 / (2 * m ^ 2)) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
        have hsq_le : (pq.1 1 - pq.2 1) ^ 2 + (pq.1 2 - pq.2 2) ^ 2 ≤ ‖pq.1 - pq.2‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg (pq.1 0 - pq.2 0)]
        rw [div_le_iff₀ hD_pos]
        have h1 : dK ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * ‖pq.1 - pq.2‖ ^ 2 := by
          dsimp only [dK]; nlinarith [sq_nonneg (2 * Real.pi)]
        calc dK ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * ‖pq.1 - pq.2‖ ^ 2 := h1
          _ = (1 / (2 * m ^ 2)) * ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
              field_simp [hm.ne']
          _ ≤ (1 / (2 * m ^ 2)) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 * D) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
          _ = (1 / (2 * m ^ 2)) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) * D := by ring
      have hAdK_le : A * dK / D ≤
          C_dK * (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) +
          C_dK * (‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) := by
        rw [mul_div_assoc]
        have h1 := mul_le_mul_of_nonneg_left hdK_le (by dsimp only [A]; positivity : 0 ≤ A)
        have ha : ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤
            ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEq_le hwp.le) (sq_nonneg _)
        have hb : ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤
            ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1)) := by
          rw [mul_comm (onShellEnergy m hm pq.1)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEp_le hwq.le) (sq_nonneg _)
        have hsum : A * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) ≤
            ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1)) +
            ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1)) := by
          dsimp only [A]
          have hnn1 : 0 ≤ ‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
            positivity
          have hnn2 : 0 ≤ ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2) := by
            positivity
          linarith
        have h2 : A * ((1 / (2 * m ^ 2)) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)) ≤
            C_dK * (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) +
            C_dK * (‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) := by
          dsimp only [C_dK]
          calc A * ((1 / (2 * m ^ 2)) * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2))
              = (1 / (2 * m ^ 2)) * (A * (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2)) := by
                ring
            _ ≤ (1 / (2 * m ^ 2)) *
                  (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1)) +
                   ‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = _ := by ring
        exact h1.trans h2
      have hBdF_le : B * dF / D ≤ C_dF * ((1 + ‖pq.1‖) ^ 6)⁻¹ := by
        have hEp_bd : onShellEnergy m hm pq.1 ≤ (1 + m) * (1 + ‖pq.1‖) := by
          have hsq : onShellEnergy m hm pq.1 ^ 2 ≤ ((1 + m) * (1 + ‖pq.1‖)) ^ 2 := by
            rw [onShellEnergy_sq]; nlinarith [norm_nonneg pq.1, hm]
          have hpos_r : 0 ≤ (1 + m) * (1 + ‖pq.1‖) :=
            mul_nonneg (by linarith) (by linarith [norm_nonneg pq.1])
          nlinarith [hwp, hpos_r]
        have hEp1_bd : onShellEnergy m hm pq.1 + 1 ≤ (2 + m) * (1 + ‖pq.1‖) := by
          nlinarith [norm_nonneg pq.1]
        have hB_le : B ≤ 2 * (2 * Real.pi) ^ 2 * (2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2 := by
          have h1 : pq.1 1 ^ 2 + pq.1 2 ^ 2 + m ^ 2 ≤ onShellEnergy m hm pq.1 ^ 2 := by
            rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (pq.1 0)]
          have h2 : pq.2 1 ^ 2 + pq.2 2 ^ 2 + m ^ 2 ≤ onShellEnergy m hm pq.2 ^ 2 := by
            rw [onShellEnergy_sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (pq.2 0)]
          have h3 : (1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2 ≤
              2 * (onShellEnergy m hm pq.1 + 1) ^ 2 := by nlinarith
          have h4 : (onShellEnergy m hm pq.1 + 1) ^ 2 ≤ ((2 + m) * (1 + ‖pq.1‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hEp1_bd 2
          dsimp only [B]
          calc (2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (pq.1 1 ^ 2 + pq.2 1 ^ 2 + pq.1 2 ^ 2 + pq.2 2 ^ 2) + m ^ 2)
              ≤ (2 * Real.pi) ^ 2 * (2 * ((2 + m) * (1 + ‖pq.1‖)) ^ 2) :=
                mul_le_mul_of_nonneg_left (h3.trans (by linarith)) (by positivity)
            _ = 2 * (2 * Real.pi) ^ 2 * (2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2 := by ring
        have hEE_bd : onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 ≤
            (2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2 := by
          have h1 : onShellEnergy m hm pq.1 ≤ (2 + m) * (1 + ‖pq.1‖) := by linarith
          calc onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2
              ≤ ((2 + m) * (1 + ‖pq.1‖)) * ((2 + m) * (1 + ‖pq.1‖)) :=
                mul_le_mul h1 (hEq_le.trans hEp1_bd) hwq.le (by positivity)
            _ = (2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2 := by ring
        have hdF_le : dF ≤ (1 / 2 : ℝ) * (L ^ 2 / (1 + ‖pq.1‖) ^ 12) * ‖pq.1 - pq.2‖ ^ 2 := by
          have hlip := hL pq.1 pq.2 hlt
          have hsq : ‖F pq.1 - F pq.2‖ ^ 2 ≤ ((L / (1 + ‖pq.1‖) ^ 6) * ‖pq.1 - pq.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
          dsimp only [dF]
          calc (1 / 2 : ℝ) * ‖F pq.1 - F pq.2‖ ^ 2
              ≤ (1 / 2 : ℝ) * ((L / (1 + ‖pq.1‖) ^ 6) * ‖pq.1 - pq.2‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = (1 / 2 : ℝ) * (L ^ 2 / (1 + ‖pq.1‖) ^ 12) * ‖pq.1 - pq.2‖ ^ 2 := by
                rw [mul_pow, div_pow, ← pow_mul]; ring
        rw [div_le_iff₀ hD_pos]
        calc B * dF
            ≤ (2 * (2 * Real.pi) ^ 2 * (2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2) *
                ((1 / 2 : ℝ) * (L ^ 2 / (1 + ‖pq.1‖) ^ 12) * ‖pq.1 - pq.2‖ ^ 2) :=
              mul_le_mul hB_le hdF_le (by dsimp only [dF]; positivity) (by positivity)
          _ = ((2 + m) ^ 2 * L ^ 2 / (m ^ 2 * (1 + ‖pq.1‖) ^ 10)) *
                ((2 * Real.pi * m) ^ 2 * ‖pq.1 - pq.2‖ ^ 2) := by
              have hp1 : (1 + ‖pq.1‖) ≠ 0 := by positivity
              field_simp [hm.ne', hp1]
          _ ≤ ((2 + m) ^ 2 * L ^ 2 / (m ^ 2 * (1 + ‖pq.1‖) ^ 10)) *
                (onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 * D) :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
          _ ≤ ((2 + m) ^ 2 * L ^ 2 / (m ^ 2 * (1 + ‖pq.1‖) ^ 10)) *
                ((2 + m) ^ 2 * (1 + ‖pq.1‖) ^ 2 * D) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEE_bd hD_pos.le) (by positivity)
          _ = (C_dF * ((1 + ‖pq.1‖) ^ 8)⁻¹) * D := by
              dsimp only [C_dF]
              have hp1 : (1 + ‖pq.1‖) ≠ 0 := by positivity
              field_simp [hm.ne', hp1]
          _ ≤ (C_dF * ((1 + ‖pq.1‖) ^ 6)⁻¹) * D := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hD_pos.le
              have h68 : (1 + ‖pq.1‖) ^ 6 ≤ (1 + ‖pq.1‖) ^ 8 :=
                pow_le_pow_right₀ (by linarith [norm_nonneg pq.1]) (by decide : 6 ≤ 8)
              exact inv_anti₀ (by positivity) h68
      have hdiv_ge : A * B / D - (A * dK / D + B * dF / D) ≤
          ((starRingEnd ℂ) (F pq.1) * F pq.2).re * (areaKernelMinus m hm pq.1 pq.2 / D) := by
        have h1 : (A * B - A * dK - B * dF) / D ≤
            ((starRingEnd ℂ) (F pq.1) * F pq.2).re * areaKernelMinus m hm pq.1 pq.2 / D :=
          div_le_div_of_nonneg_right hN_ge hD_pos.le
        have h2 : (A * B - A * dK - B * dF) / D = A * B / D - (A * dK / D + B * dF / D) := by ring
        have h3 : ((starRingEnd ℂ) (F pq.1) * F pq.2).re * areaKernelMinus m hm pq.1 pq.2 / D =
            ((starRingEnd ℂ) (F pq.1) * F pq.2).re * (areaKernelMinus m hm pq.1 pq.2 / D) := by ring
        linarith
      have hcomb : A * B / D -
          (C_dK * (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) +
           C_dK * (‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) +
           C_dF * ((1 + ‖pq.1‖) ^ 6)⁻¹) ≤
          ((starRingEnd ℂ) (F pq.1) * F pq.2).re * (areaKernelMinus m hm pq.1 pq.2 / D) := by
        linarith
      have hmul_g := mul_le_mul_of_nonneg_right hcomb (hgk_nn (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2))
      dsimp only [A, B, D, C_dK, C_dF] at hmul_g
      linarith
  · have hge : 1 ≤ ‖pq.1 - pq.2‖ := not_lt.mp hlt
    simp only [areaCoreIntegrand, hlt, hge, ↓reduceIte, add_zero, zero_sub]
    have hfm_abs : |((starRingEnd ℂ) (F pq.1) * F pq.2).re *
          (areaKernelMinus m hm pq.1 pq.2 /
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) *
          gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)| ≤
        Co_const * ((onShellEnergy m hm pq.1 ^ 2 * ‖F pq.1‖) *
          ((onShellEnergy m hm pq.2 ^ 2 * ‖F pq.2‖) *
            gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2))) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (hgk_nn _ _)]
      have hre : |((starRingEnd ℂ) (F pq.1) * F pq.2).re| ≤ ‖F pq.1‖ * ‖F pq.2‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
      have hwp := onShellEnergy_pos m hm pq.1; have hwq := onShellEnergy_pos m hm pq.2
      have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
      have h1_le_sq : (1 : ℝ) ≤ ‖pq.1 - pq.2‖ ^ 2 := by nlinarith
      have hden_lb : (2 * Real.pi * m) ^ 2 ≤
          onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 *
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) := by
        nlinarith [sq_nonneg (2 * Real.pi * m)]
      have hden_pos : 0 < lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) :=
        pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_lb) (mul_nonneg hwp.le hwq.le)
      have hinv : (|lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)|)⁻¹ ≤
          onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 / (2 * Real.pi * m) ^ 2 := by
        rw [abs_of_pos hden_pos, inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity), one_mul]
        linarith
      have hker : |areaKernelMinus m hm pq.1 pq.2| ≤
          8 * (2 * Real.pi) ^ 2 * onShellEnergy m hm pq.1 * onShellEnergy m hm pq.2 := by
        unfold areaKernelMinus
        have t := abs_sub_le (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 0 0) 0
          (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 1 1)
        rw [sub_zero, zero_sub, abs_neg] at t
        linarith [abs_kernelMinus_le_local m hm pq.1 pq.2 0 0,
          abs_kernelMinus_le_local m hm pq.1 pq.2 1 1]
      have hdiv : |areaKernelMinus m hm pq.1 pq.2| /
          |lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)| ≤
          Co_const * (onShellEnergy m hm pq.1 ^ 2 * onShellEnergy m hm pq.2 ^ 2) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul hker hinv (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq
          (by dsimp only [Co_const]; ring)
      have h1 := mul_le_mul hre hdiv (div_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      exact (mul_le_mul_of_nonneg_right h1 (hgk_nn _ _)).trans_eq (by ring)
    have hlo := (abs_le.mp hfm_abs).1
    dsimp only [Co_const] at hlo
    linarith

private theorem gravitySolution_area_error_uniform_bound (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ {ε : ℝ}, 0 < ε →
      (∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
          areaCoreIntegrand m hm f ε pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) - C_err ≤
        (∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
          areaGaussMinusIntegrand m hm f ε pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) +
        (∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
          areaGaussPlusIntegrand m hm f ε pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm))) := by
  let μ := massShellMeasure m hm
  let μ2 := μ.prod μ
  let F := massShellRestrictionFn m hm f
  obtain ⟨C_p, hCp_nn, hCp⟩ := gravitySolution_plus_area_uniform_bound m hm f
  obtain ⟨Co_q, hCo_q_nn, hCo_q⟩ := integral_gaussKernel2_energy_bound m hm f 2 (-1) (Or.inr rfl)
  obtain ⟨L, hL_nn, hL⟩ := massShellRestriction_ball_lipschitz_decay m hm f
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := bdd_energy_pow_mul_restriction_local m hm f 0
  have hE1_int : Integrable (fun p : PauliJordan.Momentum => onShellEnergy m hm p * ‖F p‖) μ :=
    (integrable_energy_pow_mul_restriction_local m hm f 1).congr
      (Filter.Eventually.of_forall fun p => by simp [F]) |>.of_measure_le_smul
      ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
  have hE2_int : Integrable (fun p : PauliJordan.Momentum => onShellEnergy m hm p ^ 2 * ‖F p‖) μ :=
    (integrable_energy_pow_mul_restriction_local m hm f 2).of_measure_le_smul
      ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
  have hF2_E2_int : Integrable (fun p : PauliJordan.Momentum =>
      ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1))) μ := by
    have h1 : Integrable (fun p : PauliJordan.Momentum =>
        M₀ * (onShellEnergy m hm p ^ 2 * ‖F p‖ + onShellEnergy m hm p * ‖F p‖)) μ :=
      (hE2_int.add hE1_int).const_mul M₀
    have hcont : Continuous (fun p : PauliJordan.Momentum =>
        ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1))) :=
      ((massShellRestrictionFn_continuous m hm f).norm.pow 2).mul
        ((onShellEnergy_contDiff m hm).continuous.mul
          ((onShellEnergy_contDiff m hm).continuous.add continuous_const))
    refine h1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have hwp : 0 < onShellEnergy m hm p := onShellEnergy_pos m hm p
    rw [Real.norm_of_nonneg (by positivity)]
    have hF_le : ‖F p‖ ≤ M₀ := by simpa [F] using hM₀ p
    have hsq : ‖F p‖ ^ 2 ≤ M₀ * ‖F p‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)
    calc ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1))
        ≤ (M₀ * ‖F p‖) * (onShellEnergy m hm p * (onShellEnergy m hm p + 1)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = M₀ * (onShellEnergy m hm p ^ 2 * ‖F p‖ + onShellEnergy m hm p * ‖F p‖) := by ring
  have hinv6_int : Integrable (fun p : PauliJordan.Momentum => ((1 + ‖p‖) ^ 6)⁻¹) μ := by
    have hsep : Integrable (fun p : PauliJordan.Momentum =>
        (1 + p 0 ^ 2)⁻¹ * (1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹) volume := by
      let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
        PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
      have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
      have hprod : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, (1 + x i ^ 2)⁻¹) volume :=
        Integrable.fintype_prod (f := fun (_ : Fin 3) (t : ℝ) => (1 + t ^ 2)⁻¹)
          fun _ => integrable_inv_one_add_sq
      refine ((hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hprod).congr
        (Filter.Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, Fin.prod_univ_three, e]
      rfl
    have hcont : Continuous (fun p : PauliJordan.Momentum => ((1 + ‖p‖) ^ 6)⁻¹) :=
      Continuous.inv₀ (f := fun p : PauliJordan.Momentum => (1 + ‖p‖) ^ 6)
        ((continuous_const.add continuous_norm).pow 6)
        (fun p => pow_ne_zero 6 (ne_of_gt (by linarith [norm_nonneg p])))
    have hvol : Integrable (fun p : PauliJordan.Momentum => ((1 + ‖p‖) ^ 6)⁻¹) volume := by
      refine hsep.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hprod_le : (1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2) ≤ (1 + ‖p‖) ^ 6 := by
        have hsq : ∀ i : Fin 3, 1 + p i ^ 2 ≤ (1 + ‖p‖) ^ 2 := fun i => by
          have hi : |p i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
          have hp2 : p i ^ 2 ≤ ‖p‖ ^ 2 := by
            rw [← sq_abs (p i)]; nlinarith [abs_nonneg (p i), norm_nonneg p]
          nlinarith [norm_nonneg p]
        calc (1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2)
            ≤ (1 + ‖p‖) ^ 2 * (1 + ‖p‖) ^ 2 * (1 + ‖p‖) ^ 2 :=
              mul_le_mul (mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity))
                (hsq 2) (by positivity) (by positivity)
          _ = (1 + ‖p‖) ^ 6 := by ring
      have hpos : 0 < (1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2) := by positivity
      calc ((1 + ‖p‖) ^ 6)⁻¹ ≤ ((1 + p 0 ^ 2) * (1 + p 1 ^ 2) * (1 + p 2 ^ 2))⁻¹ :=
            inv_anti₀ hpos hprod_le
        _ = (1 + p 0 ^ 2)⁻¹ * (1 + p 1 ^ 2)⁻¹ * (1 + p 2 ^ 2)⁻¹ := by
            rw [mul_inv, mul_inv]
    exact hvol.of_measure_le_smul ENNReal.ofReal_ne_top (massShellMeasure_le_smul_volume m hm)
  let Co_const : ℝ := 8 * (2 * Real.pi) ^ 2 / (2 * Real.pi * m) ^ 2
  let C_dK : ℝ := 1 / (2 * m ^ 2)
  let C_dF : ℝ := (2 + m) ^ 4 * L ^ 2 / m ^ 2
  let I_E2 : ℝ := ∫ p, onShellEnergy m hm p ^ 2 * ‖F p‖ ∂μ
  let I_F2 : ℝ := ∫ p, ‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1)) ∂μ
  let I_inv6 : ℝ := ∫ p, ((1 + ‖p‖) ^ 6)⁻¹ ∂μ
  have hI_E2_nn : 0 ≤ I_E2 :=
    integral_nonneg fun p => mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _)
  have hI_F2_nn : 0 ≤ I_F2 :=
    integral_nonneg fun p => mul_nonneg (sq_nonneg _) (by have := onShellEnergy_pos m hm p; positivity)
  have hI_inv6_nn : 0 ≤ I_inv6 := integral_nonneg fun p => by positivity
  let C_err : ℝ := C_p + Co_const * I_E2 * Co_q + (2 * C_dK * I_F2 + C_dF * I_inv6) * (1 / m)
  refine ⟨C_err, by positivity, fun {ε} hε => ?_⟩
  have hgk_le : ∀ a b : ℝ, gaussKernel2 ε a b ≤ 1 / ε := fun a b => by
    unfold gaussKernel2
    have h1 : Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos, sq_nonneg a, sq_nonneg b]) hε.le)
    calc (1 / ε) * Real.exp (-Real.pi * (a ^ 2 + b ^ 2) / ε)
        ≤ (1 / ε) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / ε := mul_one _
  have hgk_nn : ∀ a b : ℝ, 0 ≤ gaussKernel2 ε a b := fun a b => by unfold gaussKernel2; positivity
  let fm : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    ((starRingEnd ℂ) (F pq.1) * F pq.2).re *
      (areaKernelMinus m hm pq.1 pq.2 /
        lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
          (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) *
      gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
  let h_out : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if 1 ≤ ‖pq.1 - pq.2‖ then
      Co_const * ((onShellEnergy m hm pq.1 ^ 2 * ‖F pq.1‖) *
        ((onShellEnergy m hm pq.2 ^ 2 * ‖F pq.2‖) *
          gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)))
    else 0
  let h_dK1 : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if ‖pq.1 - pq.2‖ < 1 then
      C_dK * (‖F pq.1‖ ^ 2 * (onShellEnergy m hm pq.1 * (onShellEnergy m hm pq.1 + 1))) *
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0
  let h_dK2 : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if ‖pq.1 - pq.2‖ < 1 then
      C_dK * (‖F pq.2‖ ^ 2 * (onShellEnergy m hm pq.2 * (onShellEnergy m hm pq.2 + 1))) *
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0
  let h_dF : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if ‖pq.1 - pq.2‖ < 1 then
      C_dF * ((1 + ‖pq.1‖) ^ 6)⁻¹ * gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)
    else 0
  have hgk_cont_m : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
      gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)) := by
    have hc1p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
    have hc1q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
    have hc2p : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
    have hc2q : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul (((hc1p.sub hc1q).pow 2).add ((hc2p.sub hc2q).pow 2))).div_const ε))
  have h_out_int : Integrable h_out μ2 := by
    have hprod := (hE2_int.mul_prod hE2_int).const_mul (Co_const * (1 / ε))
    have hmeas : Measurable h_out :=
      Measurable.ite (measurableSet_le measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
        (measurable_const.mul (((((onShellEnergy_contDiff m hm).continuous.pow 2).mul
          (massShellRestrictionFn_continuous m hm f).norm).measurable.comp measurable_fst).mul
          (((((onShellEnergy_contDiff m hm).continuous.pow 2).mul
            (massShellRestrictionFn_continuous m hm f).norm).measurable.comp measurable_snd).mul
            hgk_cont_m.measurable))) measurable_const
    refine hprod.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun pq => ?_)
    have h1 := onShellEnergy_pos m hm pq.1; have h2 := onShellEnergy_pos m hm pq.2
    dsimp only [h_out]
    split_ifs
    · rw [Real.norm_of_nonneg (by have := hgk_nn (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2); positivity)]
      calc Co_const * (onShellEnergy m hm pq.1 ^ 2 * ‖F pq.1‖ *
            (onShellEnergy m hm pq.2 ^ 2 * ‖F pq.2‖ * gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2)))
          ≤ Co_const * (onShellEnergy m hm pq.1 ^ 2 * ‖F pq.1‖ *
            (onShellEnergy m hm pq.2 ^ 2 * ‖F pq.2‖ * (1 / ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hgk_le _ _) (by positivity)) (by positivity)) (by positivity)
        _ = Co_const * (1 / ε) * (onShellEnergy m hm pq.1 ^ 2 * ‖F pq.1‖ *
              (onShellEnergy m hm pq.2 ^ 2 * ‖F pq.2‖)) := by ring
    · rw [norm_zero]; positivity
  have h_out_bd : ∫ pq, h_out pq ∂μ2 ≤ Co_const * I_E2 * Co_q := by
    rw [integral_prod _ h_out_int]
    have hinner : ∀ p : PauliJordan.Momentum,
        ∫ q, h_out (p, q) ∂μ ≤ Co_const * Co_q * (onShellEnergy m hm p ^ 2 * ‖F p‖) := fun p => by
      have hthen_cont : Continuous (fun q : PauliJordan.Momentum =>
          Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) *
            ((onShellEnergy m hm q ^ 2 * ‖F q‖) * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2)))) := by
        have hc1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
        have hc2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
        have hgk : Continuous (fun q : PauliJordan.Momentum =>
            gaussKernel2 ε (p 1 - q 1) (p 2 - q 2)) :=
          continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul (((continuous_const.sub hc1).pow 2).add
              ((continuous_const.sub hc2).pow 2))).div_const ε))
        exact continuous_const.mul (continuous_const.mul
          ((((onShellEnergy_contDiff m hm).continuous.pow 2).mul
            (massShellRestrictionFn_continuous m hm f).norm).mul hgk))
      have hdom_q : Integrable (fun q : PauliJordan.Momentum =>
          Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) *
            ((onShellEnergy m hm q ^ 2 * ‖F q‖) * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2)))) μ := by
        refine (hE2_int.const_mul (Co_const * (1 / ε) * (onShellEnergy m hm p ^ 2 * ‖F p‖))).mono'
          hthen_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
        have h1 := onShellEnergy_pos m hm p; have h2 := onShellEnergy_pos m hm q
        have := hgk_nn (p 1 - q 1) (p 2 - q 2)
        rw [Real.norm_of_nonneg (by positivity)]
        calc Co_const * (onShellEnergy m hm p ^ 2 * ‖F p‖ *
              (onShellEnergy m hm q ^ 2 * ‖F q‖ * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2)))
            ≤ Co_const * (onShellEnergy m hm p ^ 2 * ‖F p‖ *
              (onShellEnergy m hm q ^ 2 * ‖F q‖ * (1 / ε))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hgk_le _ _) (by positivity)) (by positivity)) (by positivity)
          _ = Co_const * (1 / ε) * (onShellEnergy m hm p ^ 2 * ‖F p‖) *
                (onShellEnergy m hm q ^ 2 * ‖F q‖) := by ring
      have hsub_int : Integrable (fun q => h_out (p, q)) μ := by
        have hmeas : Measurable (fun q => h_out (p, q)) :=
          Measurable.ite (measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable)
            hthen_cont.measurable measurable_const
        refine hdom_q.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
        have h1 := onShellEnergy_pos m hm p; have h2 := onShellEnergy_pos m hm q
        have := hgk_nn (p 1 - q 1) (p 2 - q 2)
        dsimp only [h_out]
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
      have hpt : ∀ q, h_out (p, q) ≤
          Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) *
            ((onShellEnergy m hm q ^ 2 * ‖F q‖) * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2))) := fun q => by
        dsimp only [h_out]; split_ifs
        · exact le_rfl
        · have h1 := onShellEnergy_pos m hm p; have h2 := onShellEnergy_pos m hm q
          have := hgk_nn (p 1 - q 1) (p 2 - q 2); positivity
      have h2 := hCo_q ε p hε
      have h2' : ∫ q, onShellEnergy m hm q ^ 2 * ‖F q‖ *
          gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) ∂μ ≤ Co_q := by
        have heq : ∀ q : PauliJordan.Momentum,
            gaussKernel2 ε (p 1 + -1 * q 1) (p 2 + -1 * q 2) =
              gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) := fun q => by congr 1 <;> ring
        simpa only [heq, F] using h2
      calc ∫ q, h_out (p, q) ∂μ
          ≤ ∫ q, Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) *
              ((onShellEnergy m hm q ^ 2 * ‖F q‖) * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2))) ∂μ :=
            integral_mono hsub_int hdom_q hpt
        _ = Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) *
              ∫ q, onShellEnergy m hm q ^ 2 * ‖F q‖ * gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) ∂μ) := by
            rw [integral_const_mul, integral_const_mul]
        _ ≤ Co_const * ((onShellEnergy m hm p ^ 2 * ‖F p‖) * Co_q) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2' (mul_nonneg (pow_nonneg (onShellEnergy_pos m hm p).le 2) (norm_nonneg _)))
              (by positivity)
        _ = Co_const * Co_q * (onShellEnergy m hm p ^ 2 * ‖F p‖) := by ring
    calc ∫ p, ∫ q, h_out (p, q) ∂μ ∂μ
        ≤ ∫ p, Co_const * Co_q * (onShellEnergy m hm p ^ 2 * ‖F p‖) ∂μ :=
          integral_mono h_out_int.integral_prod_left (hE2_int.const_mul _) hinner
      _ = Co_const * I_E2 * Co_q := by rw [integral_const_mul]; dsimp only [I_E2]; ring
  have h_dK1_res := integral_unitBall_gaussKernel2_bound m hm hε
    (fun p => C_dK * (‖F p‖ ^ 2 * (onShellEnergy m hm p * (onShellEnergy m hm p + 1))))
    (measurable_const.mul (((massShellRestrictionFn_continuous m hm f).norm.pow 2).measurable.mul
      ((onShellEnergy_contDiff m hm).continuous.measurable.mul
        ((onShellEnergy_contDiff m hm).continuous.add continuous_const).measurable)))
    (fun p => by have := onShellEnergy_pos m hm p; positivity)
    (hF2_E2_int.const_mul C_dK)
  have h_dK1_int : Integrable h_dK1 μ2 := h_dK1_res.1
  have h_dK1_bd : ∫ pq, h_dK1 pq ∂μ2 ≤ C_dK * I_F2 * (1 / m) := by
    have h := h_dK1_res.2
    rw [integral_const_mul] at h
    exact h
  have h_dK2_int : Integrable h_dK2 μ2 := by
    have hsw : MeasurePreserving Prod.swap μ2 μ2 := Measure.measurePreserving_swap
    refine ((hsw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h_dK1_int).congr
      (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [Function.comp_apply, Prod.swap, h_dK1, h_dK2]
    have hgk_sym : gaussKernel2 ε (pq.2 1 - pq.1 1) (pq.2 2 - pq.1 2) =
        gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) := by
      unfold gaussKernel2; congr 2; ring
    simp only [norm_sub_rev, hgk_sym]
  have h_dK2_bd : ∫ pq, h_dK2 pq ∂μ2 ≤ C_dK * I_F2 * (1 / m) := by
    have hsw : MeasurePreserving Prod.swap μ2 μ2 := Measure.measurePreserving_swap
    have heq : ∫ pq, h_dK2 pq ∂μ2 = ∫ pq, h_dK1 pq ∂μ2 := by
      rw [← hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding h_dK1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun pq => ?_)
      dsimp only [Function.comp_apply, Prod.swap, h_dK1, h_dK2]
      have hgk_sym : gaussKernel2 ε (pq.2 1 - pq.1 1) (pq.2 2 - pq.1 2) =
          gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) := by
        unfold gaussKernel2; congr 2; ring
      simp only [norm_sub_rev, hgk_sym]
    rw [heq]; exact h_dK1_bd
  have h_dF_res := integral_unitBall_gaussKernel2_bound m hm hε
    (fun p => C_dF * ((1 + ‖p‖) ^ 6)⁻¹)
    (measurable_const.mul
      (Continuous.inv₀ (f := fun p : PauliJordan.Momentum => (1 + ‖p‖) ^ 6)
        ((continuous_const.add continuous_norm).pow 6)
        (fun p => pow_ne_zero 6 (ne_of_gt (by linarith [norm_nonneg p])))).measurable)
    (fun p => by positivity)
    (hinv6_int.const_mul C_dF)
  have h_dF_int : Integrable h_dF μ2 := h_dF_res.1
  have h_dF_bd : ∫ pq, h_dF pq ∂μ2 ≤ C_dF * I_inv6 * (1 / m) := by
    have h := h_dF_res.2
    rw [integral_const_mul] at h
    exact h
  have hfm_int : Integrable fm μ2 := by
    have hsub_base := (traceReversedMinus_integrand_integrable_local m hm f 0 0 0).sub
      (traceReversedMinus_integrand_integrable_local m hm f 0 1 1)
    have hmeas : AEStronglyMeasurable fm μ2 := by
      have hre : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          ((starRingEnd ℂ) (F pq.1) * F pq.2).re) :=
        Complex.continuous_re.comp
          (((Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f)).comp
              continuous_fst).mul
            ((massShellRestrictionFn_continuous m hm f).comp continuous_snd))
      have hp1 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_fst
      have hq1 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
      have hp2 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.1 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_fst
      have hq2 : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum => pq.2 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
      have hK : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          areaKernelMinus m hm pq.1 pq.2) := by
        simp_rw [areaKernelMinus_eq]
        exact continuous_const.mul (((hp1.mul hq1).add (hp2.mul hq2)).add continuous_const)
      have hwc := waveMomentum4_continuous_local m hm
      have hdw : ∀ μ : Fin 4, Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
            LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) := fun μ =>
        (((continuous_apply μ).comp hwc).comp continuous_fst).sub
          (((continuous_apply μ).comp hwc).comp continuous_snd)
      have hD : Continuous (fun pq : PauliJordan.Momentum × PauliJordan.Momentum =>
          lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
        simp_rw [lorentzInner_apply, Pi.sub_apply]
        exact (((((hdw 0).mul (hdw 0)).neg.add ((hdw 1).mul (hdw 1))).add
          ((hdw 2).mul (hdw 2))).add ((hdw 3).mul (hdw 3)))
      exact ((hre.measurable.mul (hK.measurable.div hD.measurable)).mul
        hgk_cont_m.measurable).aestronglyMeasurable
    refine (hsub_base.norm.const_mul (1 / ε)).mono' hmeas (Filter.Eventually.of_forall fun pq => ?_)
    dsimp only [fm]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hgk_nn _ _)]
    have heq0 : ((starRingEnd ℂ) (F pq.1) * F pq.2).re *
          (areaKernelMinus m hm pq.1 pq.2 /
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) =
        ((starRingEnd ℂ) (F pq.1) * F pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            (0 : MinkowskiSpace) μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
          (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 0 0 /
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) -
        ((starRingEnd ℂ) (F pq.1) * F pq.2 *
          Complex.exp ((∑ μ : Fin 4,
            (0 : MinkowskiSpace) μ * (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 μ -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2 μ) : ℝ) * Complex.I)).re *
          (LinearizedEinsteinExistence.kernelMinus m hm pq.1 pq.2 1 1 /
            lorentzInner
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
              (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
                LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)) := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, areaKernelMinus]
      ring
    rw [heq0, Real.norm_eq_abs, mul_comm (1 / ε)]
    exact mul_le_mul_of_nonneg_left (hgk_le _ _) (abs_nonneg _)
  have hcore_int : Integrable (areaCoreIntegrand m hm f ε) μ2 :=
    areaCoreIntegrand_integrable m hm f hε
  have hpt_main : ∀ pq : PauliJordan.Momentum × PauliJordan.Momentum,
      areaCoreIntegrand m hm f ε pq - (h_out pq + h_dK1 pq + h_dK2 pq + h_dF pq) ≤ fm pq :=
    fun pq => gravitySolution_minus_ptwise_error_bound m hm f hL hε pq
  have h12 : Integrable (fun pq => h_out pq + h_dK1 pq) μ2 := h_out_int.add h_dK1_int
  have h123 : Integrable (fun pq => h_out pq + h_dK1 pq + h_dK2 pq) μ2 := h12.add h_dK2_int
  have herr_sum_int : Integrable (fun pq => h_out pq + h_dK1 pq + h_dK2 pq + h_dF pq) μ2 :=
    h123.add h_dF_int
  have hmono := integral_mono (hcore_int.sub herr_sum_int) hfm_int hpt_main
  change ∫ pq, (areaCoreIntegrand m hm f ε pq - (h_out pq + h_dK1 pq + h_dK2 pq + h_dF pq)) ∂μ2 ≤
      ∫ pq, fm pq ∂μ2 at hmono
  rw [integral_sub hcore_int herr_sum_int,
    integral_add h123 h_dF_int,
    integral_add h12 h_dK2_int,
    integral_add h_out_int h_dK1_int] at hmono
  have hfp_lo := (abs_le.mp (hCp hε)).1
  change (∫ pq, areaCoreIntegrand m hm f ε pq ∂μ2) - C_err ≤
    (∫ pq, fm pq ∂μ2) + (∫ pq, areaGaussPlusIntegrand m hm f ε pq ∂μ2)
  dsimp only [C_err]
  linarith

private theorem gravitySolution_core_lower_bound (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 16 →
      c ≤ Real.sqrt ε *
        ∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
          areaCoreIntegrand m hm f ε pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) := by
  classical
  let μ := massShellMeasure m hm
  let μ2 := μ.prod μ
  let F := massShellRestrictionFn m hm f
  have hF_ne : ∃ p₀ : PauliJordan.Momentum, F p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hE with ⟨x, hx⟩
    have hw0 : ClassicalWaveModularEnergy.classicalWave m hm f = fun _ => 0 := by
      funext z
      unfold ClassicalWaveModularEnergy.classicalWave ClassicalWaveModularEnergy.classicalWaveFourier
      simp [F] at hall
      simp [hall]
    have hT0 : ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 = 0 := by
      unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
        ClassicalWaveModularEnergy.classicalMassPotential
      rw [hw0]
      simp [pd_const]
    linarith
  obtain ⟨p₀, hp₀⟩ := hF_ne
  let c₀ : ℝ := ‖F p₀‖ ^ 2 / 2
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hcont_norm : Continuous (fun p : PauliJordan.Momentum => ‖F p‖ ^ 2) :=
    (massShellRestrictionFn_continuous m hm f).norm.pow 2
  have hnhds : {p : PauliJordan.Momentum | c₀ < ‖F p‖ ^ 2} ∈ 𝓝 p₀ :=
    (isOpen_lt continuous_const hcont_norm).mem_nhds
      (show c₀ < ‖F p₀‖ ^ 2 by dsimp only [c₀]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hp₀)])
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hnhds
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hF_ball : ∀ p ∈ Metric.ball p₀ δ, c₀ ≤ ‖F p‖ ^ 2 := fun p hp =>
    le_of_lt (hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hp))
  let E_max : ℝ := Real.sqrt ((‖p₀‖ + 1) ^ 2 + m ^ 2)
  have hE_max_pos : 0 < E_max := Real.sqrt_pos.mpr (by positivity)
  let d₀ : ℝ := 1 / (2 * E_max)
  have hd₀_pos : 0 < d₀ := by positivity
  have hd₀_le : ∀ p ∈ Metric.ball p₀ 1, d₀ ≤ 1 / (2 * onShellEnergy m hm p) := fun p hp => by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hnorm : ‖p‖ ≤ ‖p₀‖ + 1 := by
      have h : ‖p‖ ≤ ‖p₀‖ + ‖p - p₀‖ := by
        calc ‖p‖ = ‖p₀ + (p - p₀)‖ := by abel_nf
          _ ≤ ‖p₀‖ + ‖p - p₀‖ := norm_add_le _ _
      linarith
    have hE_le : onShellEnergy m hm p ≤ E_max := by
      unfold onShellEnergy
      apply Real.sqrt_le_sqrt
      have hsq : ‖p‖ ^ 2 ≤ (‖p₀‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg p) hnorm 2
      linarith
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos (onShellEnergy_pos m hm p))
      (mul_le_mul_of_nonneg_left hE_le zero_le_two)
  let V₀ : ℝ := volume.real (Metric.ball p₀ δ)
  have hV₀_pos : 0 < V₀ := by
    dsimp only [V₀, Measure.real]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨p₀, Metric.mem_ball_self hδ_pos⟩).ne'
      (measure_ball_lt_top (x := p₀) (r := δ)).ne
  let K_core : ℝ := (c₀ / 2) * (2 * Real.pi * m) ^ 2 * Real.exp (-2 * Real.pi) /
    (3 * (2 * Real.pi) ^ 2)
  have hK_core_pos : 0 < K_core := by dsimp only [K_core]; positivity
  refine ⟨8 * d₀ ^ 2 * K_core * V₀, by positivity, fun {ε} hε hε_le => ?_⟩
  rw [← div_le_iff₀' (Real.sqrt_pos.mpr hε)]
  let r : ℝ := Real.sqrt ε
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hε
  have hr_sq : r ^ 2 = ε := Real.sq_sqrt hε.le
  have hr_le : r ≤ 1 / 4 := by
    have h1 : Real.sqrt ε ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hε_le
    have h2 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hρ_meas : Measurable (fun p : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  have hρ_lt : ∀ᵐ p ∂volume, ENNReal.ofReal (1 / (2 * onShellEnergy m hm p)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hcore_nn : ∀ pq, 0 ≤ areaCoreIntegrand m hm f ε pq := fun pq => by
    dsimp only [areaCoreIntegrand]
    split_ifs
    · by_cases hpq : pq.1 = pq.2
      · rw [hpq, sub_self, lorentzInner_apply]; simp
      · have hwp := onShellEnergy_pos m hm pq.1; have hwq := onShellEnergy_pos m hm pq.2
        have hnp : 0 < ‖pq.1 - pq.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
        have hden_ge := LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm pq.1 pq.2
        have hD_pos : 0 < lorentzInner
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2)
            (LinearizedEinsteinExistence.waveMomentum4 m hm pq.1 -
              LinearizedEinsteinExistence.waveMomentum4 m hm pq.2) :=
          pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hden_ge) (mul_nonneg hwp.le hwq.le)
        have hgk : 0 ≤ gaussKernel2 ε (pq.1 1 - pq.2 1) (pq.1 2 - pq.2 2) := by
          unfold gaussKernel2; positivity
        positivity
    · exact le_rfl
  let box : PauliJordan.Momentum → Set PauliJordan.Momentum := fun p =>
    {q | q 0 ∈ Set.Icc (p 0 - r) (p 0 + r) ∧
         q 1 ∈ Set.Icc (p 1 - r) (p 1 + r) ∧
         q 2 ∈ Set.Icc (p 2 - r) (p 2 + r)}
  let lower : PauliJordan.Momentum × PauliJordan.Momentum → ℝ := fun pq =>
    if pq.1 ∈ Metric.ball p₀ δ ∧ pq.2 ∈ box pq.1 ∧ pq.1 ≠ pq.2 then
      d₀ ^ 2 * (K_core / ε ^ 2)
    else 0
  have hcore_int : Integrable (areaCoreIntegrand m hm f ε) μ2 :=
    areaCoreIntegrand_integrable m hm f hε
  have hbox_eval : ∀ p : PauliJordan.Momentum,
      ∫ q : PauliJordan.Momentum,
        (if q ∈ box p ∧ p ≠ q then (1 : ℝ) else 0) = 8 * r ^ 3 := fun p => by
    have hae : (fun q : PauliJordan.Momentum => if q ∈ box p ∧ p ≠ q then (1 : ℝ) else 0) =ᵐ[volume]
        fun q =>
          (Set.Icc (p 0 - r) (p 0 + r)).indicator (fun _ => (1 : ℝ)) (q 0) *
          (Set.Icc (p 1 - r) (p 1 + r)).indicator (fun _ => (1 : ℝ)) (q 1) *
          (Set.Icc (p 2 - r) (p 2 + r)).indicator (fun _ => (1 : ℝ)) (q 2) := by
      have hne_ae : ∀ᵐ q ∂(volume : Measure PauliJordan.Momentum), p ≠ q := by
        rw [ae_iff]
        have hset : {q : PauliJordan.Momentum | ¬ p ≠ q} = {p} := by ext q; simp [eq_comm]
        rw [hset]; exact measure_singleton p
      filter_upwards [hne_ae] with q hneq
      by_cases h0 : q 0 ∈ Set.Icc (p 0 - r) (p 0 + r)
      · by_cases h1 : q 1 ∈ Set.Icc (p 1 - r) (p 1 + r)
        · by_cases h2 : q 2 ∈ Set.Icc (p 2 - r) (p 2 + r)
          · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            split_ifs with hcond
            · ring
            · exact absurd ⟨⟨h0, h1, h2⟩, hneq⟩ hcond
          · rw [Set.indicator_of_notMem h2]
            split_ifs with hcond
            · exact absurd hcond.1.2.2 h2
            · ring
        · rw [Set.indicator_of_notMem h1]
          split_ifs with hcond
          · exact absurd hcond.1.2.1 h1
          · ring
      · rw [Set.indicator_of_notMem h0]
        split_ifs with hcond
        · exact absurd hcond.1.1 h0
        · ring
    rw [integral_congr_ae hae, integral_momentum_sep_mul]
    have hlen : ∀ c : ℝ, ∫ t : ℝ, (Set.Icc (c - r) (c + r)).indicator (fun _ => (1 : ℝ)) t = 2 * r :=
      fun c => by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by linarith)]
        ring
    rw [hlen (p 0), hlen (p 1), hlen (p 2)]
    ring
  have hlower_le : ∀ (p q : PauliJordan.Momentum),
      lower (p, q) ≤
        (1 / (2 * onShellEnergy m hm p)) *
          ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q)) := fun p q => by
    dsimp only [lower]
    split_ifs with hcond
    · rcases hcond with ⟨hp_ball, ⟨hq0, hq1, hq2⟩, hpq⟩
      have hd0_le : |p 0 - q 0| ≤ r := abs_le.mpr ⟨by linarith [hq0.2], by linarith [hq0.1]⟩
      have hd1_le : |p 1 - q 1| ≤ r := abs_le.mpr ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
      have hd2_le : |p 2 - q 2| ≤ r := abs_le.mpr ⟨by linarith [hq2.2], by linarith [hq2.1]⟩
      have hsq_le : ‖p - q‖ ^ 2 ≤ 3 * ε := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have s0 : (p 0 - q 0) ^ 2 ≤ ε := by rw [← sq_abs, ← hr_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd0_le 2
        have s1 : (p 1 - q 1) ^ 2 ≤ ε := by rw [← sq_abs, ← hr_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
        have s2 : (p 2 - q 2) ^ 2 ≤ ε := by rw [← sq_abs, ← hr_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd2_le 2
        linarith
      have hlt1 : ‖p - q‖ < 1 := by
        have hsq1 : ‖p - q‖ ^ 2 < 1 := by linarith
        nlinarith [norm_nonneg (p - q)]
      have hp_ball1 : p ∈ Metric.ball p₀ 1 := Metric.ball_subset_ball (by linarith) hp_ball
      have hq_ball1 : q ∈ Metric.ball p₀ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hp_ball ⊢
        have hdpq : ‖p - q‖ ≤ 1 / 2 := by
          have : ‖p - q‖ ^ 2 ≤ (1 / 2) ^ 2 := by linarith
          nlinarith [norm_nonneg (p - q)]
        calc ‖q - p₀‖ = ‖(p - p₀) - (p - q)‖ := by abel_nf
          _ ≤ ‖p - p₀‖ + ‖p - q‖ := norm_sub_le _ _
          _ < 1 := by linarith
      have hd_p : d₀ ≤ 1 / (2 * onShellEnergy m hm p) := hd₀_le p hp_ball1
      have hd_q : d₀ ≤ 1 / (2 * onShellEnergy m hm q) := hd₀_le q hq_ball1
      have hD_pos : 0 < lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm p -
            LinearizedEinsteinExistence.waveMomentum4 m hm q)
          (LinearizedEinsteinExistence.waveMomentum4 m hm p -
            LinearizedEinsteinExistence.waveMomentum4 m hm q) := by
        have hnp : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
        exact pos_of_mul_pos_right
          (lt_of_lt_of_le (by positivity) (LinearizedEinsteinExistence.momentum_diff_lorentzInner_ge m hm p q))
          (mul_nonneg (onShellEnergy_pos m hm p).le (onShellEnergy_pos m hm q).le)
      have hD_le : lorentzInner
          (LinearizedEinsteinExistence.waveMomentum4 m hm p -
            LinearizedEinsteinExistence.waveMomentum4 m hm q)
          (LinearizedEinsteinExistence.waveMomentum4 m hm p -
            LinearizedEinsteinExistence.waveMomentum4 m hm q) ≤ 3 * (2 * Real.pi) ^ 2 * ε := by
        rw [lorentzInner_apply]
        simp only [Pi.sub_apply]
        have h1 : LinearizedEinsteinExistence.waveMomentum4 m hm p 1 -
            LinearizedEinsteinExistence.waveMomentum4 m hm q 1 = 2 * Real.pi * (p 0 - q 0) := by
          change 2 * Real.pi * p 0 - 2 * Real.pi * q 0 = _; ring
        have h2 : LinearizedEinsteinExistence.waveMomentum4 m hm p 2 -
            LinearizedEinsteinExistence.waveMomentum4 m hm q 2 = 2 * Real.pi * (p 1 - q 1) := by
          change 2 * Real.pi * p 1 - 2 * Real.pi * q 1 = _; ring
        have h3 : LinearizedEinsteinExistence.waveMomentum4 m hm p 3 -
            LinearizedEinsteinExistence.waveMomentum4 m hm q 3 = 2 * Real.pi * (p 2 - q 2) := by
          change 2 * Real.pi * p 2 - 2 * Real.pi * q 2 = _; ring
        rw [h1, h2, h3]
        have hsp_eq : (2 * Real.pi * (p 0 - q 0)) * (2 * Real.pi * (p 0 - q 0)) +
            (2 * Real.pi * (p 1 - q 1)) * (2 * Real.pi * (p 1 - q 1)) +
            (2 * Real.pi * (p 2 - q 2)) * (2 * Real.pi * (p 2 - q 2)) =
            (2 * Real.pi) ^ 2 * ‖p - q‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          ring
        have h0_neg : -((LinearizedEinsteinExistence.waveMomentum4 m hm p 0 -
            LinearizedEinsteinExistence.waveMomentum4 m hm q 0)) *
            (LinearizedEinsteinExistence.waveMomentum4 m hm p 0 -
              LinearizedEinsteinExistence.waveMomentum4 m hm q 0) ≤ 0 := by
          nlinarith [sq_nonneg (LinearizedEinsteinExistence.waveMomentum4 m hm p 0 -
            LinearizedEinsteinExistence.waveMomentum4 m hm q 0)]
        have hsp_le : (2 * Real.pi) ^ 2 * ‖p - q‖ ^ 2 ≤ 3 * (2 * Real.pi) ^ 2 * ε := by
          have := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (2 * Real.pi))
          linarith
        linarith
      have hgk_ge : (1 / ε) * Real.exp (-2 * Real.pi) ≤ gaussKernel2 ε (p 1 - q 1) (p 2 - q 2) := by
        unfold gaussKernel2
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have s1 : (p 1 - q 1) ^ 2 ≤ ε := by rw [← sq_abs, ← hr_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
        have s2 : (p 2 - q 2) ^ 2 ≤ ε := by rw [← sq_abs, ← hr_sq]; exact pow_le_pow_left₀ (abs_nonneg _) hd2_le 2
        rw [le_div_iff₀ hε]
        nlinarith [Real.pi_pos]
      have hcore_ge : K_core / ε ^ 2 ≤ areaCoreIntegrand m hm f ε (p, q) := by
        simp only [areaCoreIntegrand, hlt1, ↓reduceIte]
        have hA_ge : c₀ / 2 ≤ (1 / 2 : ℝ) * (‖F p‖ ^ 2 + ‖F q‖ ^ 2) := by
          have := hF_ball p hp_ball; linarith [sq_nonneg ‖F q‖]
        have hB_ge : (2 * Real.pi * m) ^ 2 ≤ (2 * Real.pi) ^ 2 *
            ((1 / 2 : ℝ) * (p 1 ^ 2 + q 1 ^ 2 + p 2 ^ 2 + q 2 ^ 2) + m ^ 2) := by
          nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg (p 1), sq_nonneg (q 1), sq_nonneg (p 2),
            sq_nonneg (q 2)]
        have hAB_ge : (c₀ / 2) * (2 * Real.pi * m) ^ 2 ≤
            ((1 / 2 : ℝ) * (‖F p‖ ^ 2 + ‖F q‖ ^ 2)) *
              ((2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (p 1 ^ 2 + q 1 ^ 2 + p 2 ^ 2 + q 2 ^ 2) + m ^ 2)) :=
          mul_le_mul hA_ge hB_ge (by positivity) (by positivity)
        have hfrac_ge : (c₀ / 2) * (2 * Real.pi * m) ^ 2 / (3 * (2 * Real.pi) ^ 2 * ε) ≤
            ((1 / 2 : ℝ) * (‖F p‖ ^ 2 + ‖F q‖ ^ 2)) *
              ((2 * Real.pi) ^ 2 *
                ((1 / 2 : ℝ) * (p 1 ^ 2 + q 1 ^ 2 + p 2 ^ 2 + q 2 ^ 2) + m ^ 2)) /
              lorentzInner
                (LinearizedEinsteinExistence.waveMomentum4 m hm p -
                  LinearizedEinsteinExistence.waveMomentum4 m hm q)
                (LinearizedEinsteinExistence.waveMomentum4 m hm p -
                  LinearizedEinsteinExistence.waveMomentum4 m hm q) :=
          div_le_div₀ (by positivity) hAB_ge hD_pos hD_le
        calc K_core / ε ^ 2
            = ((c₀ / 2) * (2 * Real.pi * m) ^ 2 / (3 * (2 * Real.pi) ^ 2 * ε)) *
                ((1 / ε) * Real.exp (-2 * Real.pi)) := by
              dsimp only [K_core]; field_simp [Real.pi_ne_zero, hε.ne']
          _ ≤ _ := mul_le_mul hfrac_ge hgk_ge (by positivity) (by positivity)
      calc d₀ ^ 2 * (K_core / ε ^ 2)
          = d₀ * (d₀ * (K_core / ε ^ 2)) := by ring
        _ ≤ (1 / (2 * onShellEnergy m hm p)) *
              ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q)) :=
            mul_le_mul hd_p (mul_le_mul hd_q hcore_ge (by positivity) (massShellDensity_pos m hm q).le)
              (by positivity) (massShellDensity_pos m hm p).le
    · exact mul_nonneg (massShellDensity_pos m hm p).le
        (mul_nonneg (massShellDensity_pos m hm q).le (hcore_nn (p, q)))
  rw [integral_prod _ hcore_int]
  have hrw_outer : ∀ p, ∫ q, areaCoreIntegrand m hm f ε (p, q) ∂μ =
      ∫ q, (1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q) := fun p => by
    rw [show μ = volume.withDensity (fun q => ENNReal.ofReal (1 / (2 * onShellEnergy m hm q))) from rfl,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm q).le, smul_eq_mul]
  rw [show μ = volume.withDensity (fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) from rfl,
    integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  have houter_eq : (fun p => (ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))).toReal •
        ∫ q, areaCoreIntegrand m hm f ε (p, q) ∂μ) =
      fun p => ∫ q, (1 / (2 * onShellEnergy m hm p)) *
        ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q)) := by
    funext p
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, smul_eq_mul, hrw_outer p,
      ← integral_const_mul]
  change 8 * d₀ ^ 2 * K_core * V₀ / Real.sqrt ε ≤
    ∫ x, (ENNReal.ofReal (1 / (2 * onShellEnergy m hm x))).toReal •
      ∫ y, areaCoreIntegrand m hm f ε (x, y) ∂μ
  rw [houter_eq]
  let ρ_nn : PauliJordan.Momentum → NNReal :=
    fun p => Real.toNNReal (1 / (2 * onShellEnergy m hm p))
  have hρ_nn_meas : AEMeasurable ρ_nn volume :=
    (continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
      (fun p => (mul_pos two_pos (onShellEnergy_pos m hm p)).ne')).measurable.real_toNNReal.aemeasurable
  have houter_int : Integrable (fun p => ∫ q, (1 / (2 * onShellEnergy m hm p)) *
      ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q))) volume := by
    have h1 := hcore_int.integral_prod_left
    change Integrable (fun p => ∫ q, areaCoreIntegrand m hm f ε (p, q) ∂μ)
      (volume.withDensity (fun p => (ρ_nn p : ENNReal))) at h1
    rw [integrable_withDensity_iff_integrable_smul₀ hρ_nn_meas] at h1
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [ρ_nn]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (massShellDensity_pos m hm p).le, smul_eq_mul,
      hrw_outer p, ← integral_const_mul]
  have hslice_int : ∀ᵐ p ∂volume, Integrable (fun q => (1 / (2 * onShellEnergy m hm p)) *
      ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q))) volume := by
    have h1 := (integrable_prod_iff hcore_int.aestronglyMeasurable).mp hcore_int |>.1
    have hae_vol : ∀ᵐ p ∂volume, Integrable (fun q => areaCoreIntegrand m hm f ε (p, q)) μ := by
      rw [show μ = volume.withDensity (fun p => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) from rfl,
        ae_withDensity_iff hρ_meas] at h1
      filter_upwards [h1] with p hp
      exact hp (ENNReal.ofReal_pos.mpr (massShellDensity_pos m hm p)).ne'
    filter_upwards [hae_vol] with p hp
    change Integrable (fun q => areaCoreIntegrand m hm f ε (p, q))
      (volume.withDensity (fun q => (ρ_nn q : ENNReal))) at hp
    rw [integrable_withDensity_iff_integrable_smul₀ hρ_nn_meas] at hp
    have hq_eq : (fun q => ρ_nn q • areaCoreIntegrand m hm f ε (p, q)) =
        fun q => (1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q) := by
      funext q
      dsimp only [ρ_nn]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (massShellDensity_pos m hm q).le, smul_eq_mul]
    rw [hq_eq] at hp
    exact hp.const_mul _
  let lowOuter : PauliJordan.Momentum → ℝ := fun p =>
    (Metric.ball p₀ δ).indicator (fun _ => d₀ ^ 2 * (K_core / ε ^ 2) * (8 * r ^ 3)) p
  have hlowOuter_int : Integrable lowOuter volume :=
    (integrableOn_const (measure_ball_lt_top (x := p₀) (r := δ)).ne).integrable_indicator
      Metric.isOpen_ball.measurableSet
  have hlowOuter_eval : ∫ p, lowOuter p = 8 * d₀ ^ 2 * K_core * V₀ / Real.sqrt ε := by
    dsimp only [lowOuter]
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul]
    change V₀ * (d₀ ^ 2 * (K_core / ε ^ 2) * (8 * r ^ 3)) = 8 * d₀ ^ 2 * K_core * V₀ / r
    have hr3 : r ^ 3 = ε * r := by rw [pow_succ, hr_sq]
    rw [hr3]
    field_simp [hε.ne', hr_pos.ne']
    rw [hr_sq]
  have hlow_slice_le : ∀ᵐ p ∂volume, lowOuter p ≤
      ∫ q, (1 / (2 * onShellEnergy m hm p)) *
        ((1 / (2 * onShellEnergy m hm q)) * areaCoreIntegrand m hm f ε (p, q)) := by
    filter_upwards [hslice_int] with p hp_int
    by_cases hp : p ∈ Metric.ball p₀ δ
    · have hlow_eq : lowOuter p = ∫ q, lower (p, q) := by
        dsimp only [lowOuter, lower]
        rw [Set.indicator_of_mem hp]
        have hfun : (fun q => if p ∈ Metric.ball p₀ δ ∧ q ∈ box p ∧ p ≠ q then
            d₀ ^ 2 * (K_core / ε ^ 2) else 0) =
            fun q => (d₀ ^ 2 * (K_core / ε ^ 2)) * (if q ∈ box p ∧ p ≠ q then (1 : ℝ) else 0) := by
          funext q; simp only [hp, true_and]; split_ifs <;> ring
        rw [hfun, integral_const_mul, hbox_eval p]
      have hlow_int_q : Integrable (fun q => lower (p, q)) volume := by
        have hdom_q : Integrable (fun q : PauliJordan.Momentum =>
            (Set.Icc (p 0 - r) (p 0 + r)).indicator (fun _ => (1 : ℝ)) (q 0) *
            (Set.Icc (p 1 - r) (p 1 + r)).indicator (fun _ => (1 : ℝ)) (q 1) *
            (Set.Icc (p 2 - r) (p 2 + r)).indicator (fun _ => (1 : ℝ)) (q 2)) volume := by
          let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
            PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
          have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
          let Fc : Fin 3 → ℝ → ℝ := ![
            (Set.Icc (p 0 - r) (p 0 + r)).indicator (fun _ => (1 : ℝ)),
            (Set.Icc (p 1 - r) (p 1 + r)).indicator (fun _ => (1 : ℝ)),
            (Set.Icc (p 2 - r) (p 2 + r)).indicator (fun _ => (1 : ℝ))]
          have hprod : Integrable (fun x : Fin 3 → ℝ => ∏ i : Fin 3, Fc i (x i)) volume :=
            Integrable.fintype_prod fun i => by
              fin_cases i <;>
                exact (integrableOn_const (measure_Icc_lt_top).ne).integrable_indicator
                  measurableSet_Icc
          refine ((hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hprod).congr
            (Filter.Eventually.of_forall fun q => by
              simp [Function.comp_apply, Fin.prod_univ_three, Fc, e])
        have hmeas_q : Measurable (fun q => lower (p, q)) := by
          have hm0 : MeasurableSet {q : PauliJordan.Momentum | q 0 ∈ Set.Icc (p 0 - r) (p 0 + r)} :=
            measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
          have hm1 : MeasurableSet {q : PauliJordan.Momentum | q 1 ∈ Set.Icc (p 1 - r) (p 1 + r)} :=
            measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
          have hm2 : MeasurableSet {q : PauliJordan.Momentum | q 2 ∈ Set.Icc (p 2 - r) (p 2 + r)} :=
            measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
          have hbox_m : MeasurableSet (box p) := hm0.inter (hm1.inter hm2)
          have hne_m : MeasurableSet {q : PauliJordan.Momentum | p ≠ q} :=
            (isClosed_singleton (x := p)).measurableSet.compl.congr (by ext q; simp [eq_comm])
          have hset_m : MeasurableSet {q : PauliJordan.Momentum | p ∈ Metric.ball p₀ δ ∧ q ∈ box p ∧ p ≠ q} :=
            (MeasurableSet.const _).inter (hbox_m.inter hne_m)
          exact Measurable.ite hset_m measurable_const measurable_const
        refine (hdom_q.const_mul (d₀ ^ 2 * (K_core / ε ^ 2))).mono' hmeas_q.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q => ?_)
        dsimp only [lower]
        split_ifs with hc
        · rcases hc with ⟨_, ⟨hq0, hq1, hq2⟩, _⟩
          rw [Real.norm_of_nonneg (by positivity), Set.indicator_of_mem hq0,
            Set.indicator_of_mem hq1, Set.indicator_of_mem hq2]
          ring_nf; exact le_rfl
        · rw [norm_zero]
          have hnn : 0 ≤ (Set.Icc (p 0 - r) (p 0 + r)).indicator (fun _ => (1 : ℝ)) (q 0) *
              (Set.Icc (p 1 - r) (p 1 + r)).indicator (fun _ => (1 : ℝ)) (q 1) *
              (Set.Icc (p 2 - r) (p 2 + r)).indicator (fun _ => (1 : ℝ)) (q 2) :=
            mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          exact mul_nonneg (by positivity) hnn
      rw [hlow_eq]
      exact integral_mono hlow_int_q hp_int (hlower_le p)
    · dsimp only [lowOuter]
      rw [Set.indicator_of_notMem hp]
      exact integral_nonneg fun q => mul_nonneg (massShellDensity_pos m hm p).le
        (mul_nonneg (massShellDensity_pos m hm q).le (hcore_nn (p, q)))
  rw [← hlowOuter_eval]
  exact integral_mono_ae hlowOuter_int houter_int hlow_slice_le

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
  have hnot_int : ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
    intro hu_int
    let u : (Fin 2 → ℝ) → ℝ := fun y =>
      LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3
    let M : ℝ := ∫ y : Fin 2 → ℝ, ‖u y‖
    have hM_nn : 0 ≤ M := integral_nonneg fun y => norm_nonneg (u y)
    obtain ⟨C_err, hC_err_nn, hC_err⟩ := gravitySolution_area_error_uniform_bound m hm f
    obtain ⟨c, hc_pos, hc_lb⟩ := gravitySolution_core_lower_bound m hm f hE
    let T : ℝ := C_err + M / (16 * G) + 1
    have hT_pos : 0 < T := by positivity
    let ε : ℝ := min (1 / 16) ((c / (2 * T)) ^ 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le : ε ≤ 1 / 16 := min_le_left _ _
    have hsqrt_le : Real.sqrt ε ≤ c / (2 * T) := by
      calc Real.sqrt ε ≤ Real.sqrt ((c / (2 * T)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = c / (2 * T) := Real.sqrt_sq (by positivity)
    have hbig : 2 * T ≤ c / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε_pos)]
      have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ 2 * T)
      have h2 : 2 * T * (c / (2 * T)) = c := by field_simp [hT_pos.ne']
      linarith
    have hupper : ∫ y : Fin 2 → ℝ,
        Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) * u y ≤ M := by
      have hw_cont : Continuous (fun y : Fin 2 → ℝ =>
          Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)))
      have hw_le1 : ∀ y : Fin 2 → ℝ, Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) ≤ 1 := fun y =>
        Real.exp_le_one_iff.mpr (by
          have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε_pos
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
      have hwu_int : Integrable (fun y : Fin 2 → ℝ =>
          Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) * u y) volume :=
        hu_int.norm.mono' (hw_cont.aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (norm_nonneg _) (hw_le1 y))
      refine integral_mono hwu_int hu_int.norm fun y => ?_
      have h1 : Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) * u y ≤
          Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) * ‖u y‖ :=
        mul_le_mul_of_nonneg_left (le_abs_self (u y)) (Real.exp_pos _).le
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) (hw_le1 y))
    have hdecomp := gravitySolution_regularized_area_decomp m hm G f hε_pos
    have herr := hC_err hε_pos
    have hcore : c / Real.sqrt ε ≤
        ∫ pq : PauliJordan.Momentum × PauliJordan.Momentum,
          areaCoreIntegrand m hm f ε pq
          ∂((massShellMeasure m hm).prod (massShellMeasure m hm)) :=
      (div_le_iff₀' (Real.sqrt_pos.mpr hε_pos)).mpr (hc_lb hε_pos hε_le)
    have hlow : 16 * G * (2 * T - C_err) ≤
        ∫ y : Fin 2 → ℝ, Real.exp (-Real.pi * ε * (y 0 ^ 2 + y 1 ^ 2)) * u y := by
      rw [hdecomp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h16G : 16 * G * (2 * T - C_err) = 16 * G * C_err + 2 * M + 32 * G := by
      dsimp only [T]; field_simp [hG.ne']; ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * G) hC_err_nn]
  refine ⟨hnot_int, fun hconv => hnot_int ?_⟩
  have h1 := hconv.plane_area_integrable 1 0
  refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpb : LinearizedAreaIdentity.pullbackPerturbation 1
      (LinearizedEinsteinExistence.gravitySolution m hm G f)
      (LinearizedAreaIdentity.stdEdgeParam 0 y) =
      LinearizedEinsteinExistence.gravitySolution m hm G f
        (LinearizedAreaIdentity.stdEdgeParam 0 y) := by
    unfold LinearizedAreaIdentity.pullbackPerturbation
    have hL : (sl2c_to_lorentz (1 : PoincareCover).2).val = 1 := by
      change (sl2c_to_lorentz (1 : SL2C)).val = 1
      rw [map_one]; exact RestrictedLorentzGroup.one_val
    have ht : (1 : PoincareCover).1 = 0 := rfl
    simp [hL, ht]
  rw [hpb]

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
  intro hm₂
  constructor
  · let p₁ : EuclideanSpace ℝ (Fin 4) := massShellEmbed m₁ hm₁ 0
    let r : ℝ := min (m₁ / 2) ((m₂ - m₁) / 2)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have hr1 : r ≤ m₁ / 2 := min_le_left _ _
    have hr2 : r ≤ (m₂ - m₁) / 2 := min_le_right _ _
    obtain ⟨g, hg_sub, hg_cs, hg_sm, _, hg_one⟩ :=
      exists_contDiff_tsupport_subset (s := Metric.ball p₁ r) (x := p₁) (n := ⊤)
        (Metric.ball_mem_nhds p₁ hr)
    let gE : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => g x + g (-x)
    have hgE_cs : HasCompactSupport gE :=
      hg_cs.add (hg_cs.comp_homeomorph (Homeomorph.neg _))
    have hgE_sm : ContDiff ℝ ∞ gE := hg_sm.add (hg_sm.comp contDiff_neg)
    have hgE_even : ∀ x, gE (-x) = gE x := fun x => by simp [gE, add_comm]
    have hp1_0 : p₁ 0 = m₁ := onShellEnergy_zero m₁ hm₁
    have hg_zero_of_dist : ∀ x : EuclideanSpace ℝ (Fin 4), r ≤ |x 0 - m₁| → g x = 0 := fun x hx => by
      by_contra hne
      have hmem : x ∈ Metric.ball p₁ r := hg_sub (subset_tsupport g hne)
      rw [Metric.mem_ball, dist_eq_norm] at hmem
      have h0 : |x 0 - m₁| ≤ ‖x - p₁‖ := by
        rw [← hp1_0]
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - p₁) 0
      linarith
    have hgE_p1 : gE p₁ = 1 := by
      have hneg : g (-p₁) = 0 := hg_zero_of_dist (-p₁) (by
        have h0 : (-p₁) 0 = -m₁ := by simp [hp1_0]
        rw [h0, show -m₁ - m₁ = -(2 * m₁) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith)
      simp [gE, hg_one, hneg]
    have hgE_m2 : ∀ p : PauliJordan.Momentum, gE (massShellEmbed m₂ hm₂ p) = 0 := fun p => by
      let q := massShellEmbed m₂ hm₂ p
      have hq0 : m₂ ≤ q 0 := onShellEnergy_ge_mass m₂ hm₂ p
      have hpos : g q = 0 := hg_zero_of_dist q (by
        rw [abs_of_nonneg (by linarith)]; linarith)
      have hneg : g (-q) = 0 := hg_zero_of_dist (-q) (by
        have h0 : (-q) 0 = -q 0 := rfl
        rw [h0, show -q 0 - m₁ = -(q 0 + m₁) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith)
      change g q + g (-q) = 0
      rw [hpos, hneg, add_zero]
    let hS_re : SchwartzSpace4 := hgE_cs.toSchwartzMap hgE_sm
    let hS : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ := hS_re.postcompCLM Complex.ofRealCLM
    let fC : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ := FourierTransform.fourier hS
    let f : SchwartzSpace4 := fC.postcompCLM Complex.reCLM
    have hfC_im : ∀ x : EuclideanSpace ℝ (Fin 4), (fC x).im = 0 := fun x => by
      change (FourierTransform.fourier hS x).im = 0
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      have hint_c : Integrable (fun v : EuclideanSpace ℝ (Fin 4) =>
          Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) • hS v) volume := by
        refine (hS.integrable (μ := volume)).bdd_mul (c := 1) ?_
          (Filter.Eventually.of_forall fun v => by rw [Complex.norm_exp_ofReal_mul_I])
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).aestronglyMeasurable
      have him_comm : (∫ v : EuclideanSpace ℝ (Fin 4),
            Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) • hS v).im =
          ∫ v : EuclideanSpace ℝ (Fin 4),
            (Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) • hS v).im :=
        (Complex.imCLM.integral_comp_comm hint_c).symm
      rw [him_comm]
      have hpoint : ∀ v : EuclideanSpace ℝ (Fin 4),
          (Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) • hS v).im =
            -Real.sin (2 * Real.pi * inner ℝ v x) * gE v := fun v => by
        change (Complex.exp (↑(-2 * Real.pi * inner ℝ v x) * Complex.I) * (gE v : ℂ)).im = _
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_add, show -2 * Real.pi * inner ℝ v x = -(2 * Real.pi * inner ℝ v x) by ring,
          Real.sin_neg, neg_mul]
      simp_rw [hpoint]
      have hodd : ∫ v : EuclideanSpace ℝ (Fin 4), -Real.sin (2 * Real.pi * inner ℝ v x) * gE v =
          -(∫ v : EuclideanSpace ℝ (Fin 4), -Real.sin (2 * Real.pi * inner ℝ v x) * gE v) := by
        conv_lhs => rw [← integral_neg_eq_self (fun v : EuclideanSpace ℝ (Fin 4) =>
          -Real.sin (2 * Real.pi * inner ℝ v x) * gE v) volume]
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [inner_neg_left, mul_neg, Real.sin_neg, hgE_even v]
        ring
      linarith
    have htoC : toComplexSchwartz f = fC := by
      ext x
      change Complex.ofRealCLM ((fC x).re) = fC x
      apply Complex.ext
      · simp
      · simp [hfC_im x]
    have hres_eq : ∀ {m : ℝ} (hm : 0 < m) (p : PauliJordan.Momentum),
        massShellRestrictionFn m hm f p = (gE (massShellEmbed m hm p) : ℂ) := fun hm p => by
      change FourierTransform.fourierInv (toComplexSchwartz f) (massShellEmbed _ hm p) = _
      rw [htoC]
      have hinv : FourierTransform.fourierInv fC = hS := FourierTransform.fourierInv_fourier_eq hS
      rw [hinv]
      rfl
    have hres1_ne : massShellRestrictionFn m₁ hm₁ f ≠ 0 := by
      intro h0
      have hval := congrFun h0 0
      rw [hres_eq hm₁ 0] at hval
      change (gE p₁ : ℂ) = 0 at hval
      rw [hgE_p1, Complex.ofReal_one] at hval
      exact one_ne_zero hval
    obtain ⟨hw1, ⟨x₀, hT1_0⟩, hG1_0, _⟩ :=
      LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m₁ hm₁ G₁ hG₁ f hres1_ne
    have hS1_pos : ∃ (g₀ : PoincareCover) (s : ℝ),
        0 < CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₁ hm₁ f g₀ s := by
      let g₀ : PoincareCover := (![x₀ 0, x₀ 1 - 1, x₀ 2, x₀ 3], 1)
      refine ⟨g₀, 0, ?_⟩
      rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
        hm₁ f g₀ 0).2]
      unfold NullRayEntropyDerivative.poincareWedgeEnergy
      have h2pi : 0 < 2 * Real.pi := by positivity
      refine mul_pos h2pi ?_
      let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
        PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
      let f' : SchwartzSpace4 := poincareActTestFn g₀⁻¹ f
      let F : (Fin 3 → ℝ) → ℝ := fun x =>
        (x 0 - 0) * quad
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f
            (NullRayEntropyDerivative.poincarePoint
              (NullRayEntropyDerivative.poincareCoverToGroup g₀)
              (NullRayEntropyDerivative.slicePoint 0 x)))
          (lorentzAction (NullRayEntropyDerivative.poincareCoverToGroup g₀).2
            NullRayEntropyDerivative.stdTimeVec)
          (lorentzAction (NullRayEntropyDerivative.poincareCoverToGroup g₀).2
            NullRayEntropyDerivative.stdTimeVec)
      have hF_eq : ∀ x : Fin 3 → ℝ,
          F x = x 0 * ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f'
            (NullRayEntropyDerivative.slicePoint 0 x) 0 0 := fun x => by
        dsimp only [F, f']
        rw [sub_zero]
        have hT := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv
          m₁ hm₁ g₀ f (NullRayEntropyDerivative.slicePoint 0 x)
        have h1 : (NullRayEntropyDerivative.poincareCoverToGroup g₀).2 = 1 := by
          change sl2c_to_lorentz (1 : SL2C) = 1
          exact map_one sl2c_to_lorentz
        have hpt : NullRayEntropyDerivative.poincarePoint
            (NullRayEntropyDerivative.poincareCoverToGroup g₀)
            (NullRayEntropyDerivative.slicePoint 0 x) =
            (sl2c_to_lorentz g₀.2).val.mulVec (NullRayEntropyDerivative.slicePoint 0 x) + g₀.1 := rfl
        have hstd : lorentzAction (NullRayEntropyDerivative.poincareCoverToGroup g₀).2
            NullRayEntropyDerivative.stdTimeVec = NullRayEntropyDerivative.stdTimeVec := by
          rw [h1]; ext μ; simp [lorentzAction, RestrictedLorentzGroup.one_val]
        have hq : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
            quad M NullRayEntropyDerivative.stdTimeVec NullRayEntropyDerivative.stdTimeVec = M 0 0 :=
          fun M => by
            simp [quad, dotProduct, Matrix.mulVec, NullRayEntropyDerivative.stdTimeVec,
              Fin.sum_univ_four]
        have hmat : ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f'
            (NullRayEntropyDerivative.slicePoint 0 x) 0 0 =
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f
              ((sl2c_to_lorentz g₀.2).val.mulVec
                (NullRayEntropyDerivative.slicePoint 0 x) + g₀.1) 0 0 := by
          rw [hT]
          have hL : (sl2c_to_lorentz g₀.2).val = 1 := by
            change (sl2c_to_lorentz (1 : SL2C)).val = 1
            rw [map_one]; exact RestrictedLorentzGroup.one_val
          simp [hL]
        rw [hstd, hq, hpt, hmat]
      have hF_int : Integrable F volume := by
        have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
        have hint_p := ClassicalWaveModularEnergy.integrable_boost_classicalWaveStressEnergy
          m₁ hm₁ f'
        have hcomp : Integrable (F ∘ e) volume := by
          refine hint_p.congr (Filter.Eventually.of_forall fun x => ?_)
          change x 0 * ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f'
              (CutWedgeRelativeEntropy.spacetimePoint 0 x) 0 0 = F (e x)
          rw [hF_eq (e x)]
          rfl
        exact (hmp.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp hcomp
      have hF_cont : Continuous F := by
        have hT_cont : Continuous (fun z : MinkowskiSpace =>
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f' z 0 0) :=
          continuousOn_univ.mp
            ((ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m₁ hm₁ f') 0 0).continuousOn
        have hsl_cont : Continuous (fun x : Fin 3 → ℝ => NullRayEntropyDerivative.slicePoint 0 x) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_apply 0
            · exact continuous_apply 1
            · exact continuous_apply 2
        have heq : F = fun x => x 0 * ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f'
            (NullRayEntropyDerivative.slicePoint 0 x) 0 0 := funext hF_eq
        rw [heq]
        exact (continuous_apply 0).mul (hT_cont.comp hsl_cont)
      have hF_nn : ∀ x ∈ NullRayEntropyDerivative.wedgeHalfSpace 0, 0 ≤ F x := fun x hx => by
        rw [hF_eq x]
        exact mul_nonneg (le_of_lt hx)
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero_nonneg m₁ hm₁ f' _)
      have hx1_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ NullRayEntropyDerivative.wedgeHalfSpace 0 := by
        change (0 : ℝ) < (![1, 0, 0] : Fin 3 → ℝ) 0
        norm_num
      have hF_pos1 : 0 < F ![1, 0, 0] := by
        have hL : (sl2c_to_lorentz g₀.2).val = 1 := by
          change (sl2c_to_lorentz (1 : SL2C)).val = 1
          rw [map_one]; exact RestrictedLorentzGroup.one_val
        have hpt : (sl2c_to_lorentz g₀.2).val.mulVec
            (NullRayEntropyDerivative.slicePoint 0 ![1, 0, 0]) + g₀.1 = x₀ := by
          ext i
          simp only [hL, Matrix.one_mulVec, Pi.add_apply,
            NullRayEntropyDerivative.slicePoint, g₀]
          fin_cases i <;> simp
        have h1 : (NullRayEntropyDerivative.poincareCoverToGroup g₀).2 = 1 := by
          change sl2c_to_lorentz (1 : SL2C) = 1
          exact map_one sl2c_to_lorentz
        have hstd : lorentzAction (NullRayEntropyDerivative.poincareCoverToGroup g₀).2
            NullRayEntropyDerivative.stdTimeVec = NullRayEntropyDerivative.stdTimeVec := by
          rw [h1]; ext μ; simp [lorentzAction, RestrictedLorentzGroup.one_val]
        have hq : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
            quad M NullRayEntropyDerivative.stdTimeVec NullRayEntropyDerivative.stdTimeVec = M 0 0 :=
          fun M => by
            simp [quad, dotProduct, Matrix.mulVec, NullRayEntropyDerivative.stdTimeVec,
              Fin.sum_univ_four]
        dsimp only [F]
        rw [hstd, hq]
        change ((![1, 0, 0] : Fin 3 → ℝ) 0 - 0) *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f
            ((sl2c_to_lorentz g₀.2).val.mulVec
              (NullRayEntropyDerivative.slicePoint 0 ![1, 0, 0]) + g₀.1) 0 0 > 0
        rw [hpt]
        have h10 : ((![1, 0, 0] : Fin 3 → ℝ) 0 - 0) = 1 := by norm_num
        rw [h10, one_mul]
        exact hT1_0
      have hopen : IsOpen (NullRayEntropyDerivative.wedgeHalfSpace 0 ∩ Function.support F) := by
        have ho1 : IsOpen (NullRayEntropyDerivative.wedgeHalfSpace 0) :=
          isOpen_lt continuous_const (continuous_apply 0)
        have ho2 : IsOpen (Function.support F) :=
          isOpen_ne_fun hF_cont continuous_const
        exact ho1.inter ho2
      have hmeas_w : MeasurableSet (NullRayEntropyDerivative.wedgeHalfSpace 0) :=
        (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' hmeas_w).mpr (Filter.Eventually.of_forall hF_nn)) hF_int.integrableOn]
      rw [Set.inter_comm]
      exact hopen.measure_pos volume ⟨![1, 0, 0], hx1_mem, hF_pos1.ne'⟩
    have hw2 : ∀ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m₂ hm₂ f x = 0 :=
      fun x => by
        unfold ClassicalWaveModularEnergy.classicalWave
          ClassicalWaveModularEnergy.classicalWaveFourier
        have hz : ∀ p : PauliJordan.Momentum, massShellRestrictionFn m₂ hm₂ f p = 0 := fun p => by
          rw [hres_eq hm₂ p, hgE_m2 p, Complex.ofReal_zero]
        simp [hz]
    have hT2 : ∀ x : MinkowskiSpace,
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m₂ hm₂ f x = 0 := fun x => by
      have hfun : ClassicalWaveModularEnergy.classicalWave m₂ hm₂ f = fun _ => 0 := funext hw2
      ext a b
      unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
        ClassicalWaveModularEnergy.classicalMassPotential
      rw [hfun]
      simp [pd_const]
    have hS2 : ∀ (g : PoincareCover) (s : ℝ),
        CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m₂ hm₂ f g s = 0 := fun g s => by
      rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
        hm₂ f g s).2]
      unfold NullRayEntropyDerivative.poincareWedgeEnergy
      simp [hT2, quad]
    have hG2 : ∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedEinsteinExistence.gravitySolution m₂ hm₂ G₁ f) a b x = 0 :=
      fun x a b => by
        rw [LinearizedEinsteinExistence.gravitySolution_linearized_einstein m₂ hm₂ G₁ f x a b]
        have hT2' : LinearizedEinsteinExistence.classicalWaveStressEnergy m₂ hm₂ f x a b = 0 :=
          congrFun (congrFun (hT2 x) a) b
        rw [hT2', mul_zero]
    exact ⟨f, hw1, ⟨x₀, hT1_0⟩, hS1_pos, hG1_0, hw2, hT2, hS2, hG2⟩
  · obtain ⟨f, h, _, _, ⟨x₀, hT0⟩, hadm, _, _, _, hEin₁, _⟩ :=
      CoherentEntropyAreaEinsteinEquiv.exists_nonzero_wave_admissible_araki_einstein_witness hm₁ hG₁
    have hbal₁ :=
      (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
        hm₁ hG₁ hadm f).mpr hEin₁
    refine ⟨f, h, hadm, ⟨hG₁, hbal₁⟩, fun hbal₂ => ?_⟩
    have hEin₂ :=
      (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
        hm₁ hG₂ hadm f).mp hbal₂.2 x₀ 0 0
    have hEq : 8 * Real.pi * G₁ *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x₀ 0 0 =
        8 * Real.pi * G₂ *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x₀ 0 0 :=
      (hEin₁ x₀ 0 0).symm.trans hEin₂
    have hfac : 8 * Real.pi *
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x₀ 0 0 ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    apply hGne
    have hmul : (G₁ - G₂) * (8 * Real.pi *
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m₁ hm₁ f x₀ 0 0) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfac)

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

assert_no_sorry link1_vacuum_coherent_entropy_to_stress_balance
assert_no_sorry link2_stress_balance_to_linearized_einstein
assert_no_sorry link2_linearized_einstein_to_stress_balance
assert_no_sorry link3_linearized_einstein_to_harmonic_wave_eq
assert_no_sorry link4_harmonic_wave_eq_to_newton_poisson
assert_no_sorry coherent_balance_end_to_end_chain
assert_no_sorry static_coherent_wave_vanishes
assert_no_sorry weak_static_source_end_to_end_chain
assert_no_sorry end_to_end_chain_combined_witness
assert_no_sorry necessity_admissible_perturbation_counterexample
assert_no_sorry necessity_all_wedges_in_balance_counterexample
assert_no_sorry necessity_area_balance_counterexample
assert_no_sorry necessity_area_balance_nonzero_wave_counterexample
assert_no_sorry necessity_harmonic_gauge_counterexample
assert_no_sorry necessity_conserved_matter_counterexample
assert_no_sorry necessity_quasistatic_potential_counterexample
assert_no_sorry necessity_pressureless_source_counterexample
assert_no_sorry gravitySolution_not_convergentArea_of_nonzero_energy
assert_no_sorry l01_to_l03_meets_dictionary_and_scale_gap
assert_no_sorry l07_mass_and_coupling_underdetermined_by_causal_cone

assert_pure_kernel link1_vacuum_coherent_entropy_to_stress_balance
assert_pure_kernel link2_stress_balance_to_linearized_einstein
assert_pure_kernel link2_linearized_einstein_to_stress_balance
assert_pure_kernel link3_linearized_einstein_to_harmonic_wave_eq
assert_pure_kernel link4_harmonic_wave_eq_to_newton_poisson
assert_pure_kernel coherent_balance_end_to_end_chain
assert_pure_kernel static_coherent_wave_vanishes
assert_pure_kernel weak_static_source_end_to_end_chain
assert_pure_kernel end_to_end_chain_combined_witness
assert_pure_kernel necessity_admissible_perturbation_counterexample
assert_pure_kernel necessity_all_wedges_in_balance_counterexample
assert_pure_kernel necessity_area_balance_counterexample
assert_pure_kernel necessity_area_balance_nonzero_wave_counterexample
assert_pure_kernel necessity_harmonic_gauge_counterexample
assert_pure_kernel necessity_conserved_matter_counterexample
assert_pure_kernel necessity_quasistatic_potential_counterexample
assert_pure_kernel necessity_pressureless_source_counterexample
assert_pure_kernel gravitySolution_not_convergentArea_of_nonzero_energy
assert_pure_kernel l01_to_l03_meets_dictionary_and_scale_gap
assert_pure_kernel l07_mass_and_coupling_underdetermined_by_causal_cone

assert_statement_coupled link1_vacuum_coherent_entropy_to_stress_balance
  [OpenStep_ConservedDecayingMatter, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    arakiRelativeEntropy, CutWedgeRelativeEntropy.poincareWedgeCutRelativeData,
    OpenStep_L10_CoherentAreaBalance, OpenStep_L10_StressAreaBalance]
assert_statement_coupled link2_stress_balance_to_linearized_einstein
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, linEinstein, einsteinMatrix, perturbedMetric]
assert_statement_coupled link2_linearized_einstein_to_stress_balance
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    linEinstein, OpenStep_L10_StressAreaBalance]
assert_statement_coupled link3_linearized_einstein_to_harmonic_wave_eq
  [OpenStep_HarmonicGauge, linEinstein, flatDalembertian, traceReversed]
assert_statement_coupled link4_harmonic_wave_eq_to_newton_poisson
  [flatDalembertian, traceReversed, spatialLaplacian, newtonPotential,
    OpenStep_QuasiStaticPotential, OpenStep_PressurelessSource]
assert_statement_coupled coherent_balance_end_to_end_chain
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_L10_CoherentAreaBalance,
    OpenStep_HarmonicGauge, linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    einsteinMatrix, perturbedMetric, flatDalembertian, traceReversed,
    spatialLaplacian, newtonPotential]
assert_statement_coupled static_coherent_wave_vanishes
  [ClassicalWaveModularEnergy.classicalWave,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled weak_static_source_end_to_end_chain
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, linEinstein, flatDalembertian, traceReversed,
    spatialLaplacian, newtonPotential]
assert_statement_coupled end_to_end_chain_combined_witness
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_L10_CoherentAreaBalance,
    OpenStep_HarmonicGauge, LinearizedEinsteinExistence.localizedVacuumGW, linRiemann,
    flatDalembertian, traceReversed, smoothedPointMassPerturbation, smoothedPlummerStress,
    OpenStep_ConservedDecayingMatter, OpenStep_L10_StressAreaBalance,
    OpenStep_QuasiStaticPotential, OpenStep_PressurelessSource, spatialLaplacian,
    newtonPotential, smoothedPlummerDensity]
assert_statement_coupled necessity_admissible_perturbation_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, linEinstein, flatDalembertian, traceReversed,
    spatialLaplacian, newtonPotential]
assert_statement_coupled necessity_all_wedges_in_balance_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_HarmonicGauge,
    OpenStep_L10_CoherentAreaBalance, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled necessity_area_balance_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_CoherentAreaBalance, OpenStep_L10_StressAreaBalance,
    OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential, OpenStep_PressurelessSource,
    linEinstein, flatDalembertian, traceReversed, spatialLaplacian, newtonPotential]
assert_statement_coupled necessity_area_balance_nonzero_wave_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_L10_CoherentAreaBalance,
    OpenStep_HarmonicGauge, linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    flatDalembertian, traceReversed]
assert_statement_coupled necessity_harmonic_gauge_counterexample
  [LinearizedAreaIdentity.pureGauge, OpenStep_L07_AdmissiblePerturbation,
    OpenStep_ConservedDecayingMatter, OpenStep_L10_CoherentAreaBalance,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, linEinstein, flatDalembertian, traceReversed,
    spatialLaplacian, newtonPotential]
assert_statement_coupled necessity_conserved_matter_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, linEinstein, spatialLaplacian, newtonPotential]
assert_statement_coupled necessity_quasistatic_potential_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, flatDalembertian, traceReversed,
    spatialLaplacian, newtonPotential]
assert_statement_coupled necessity_pressureless_source_counterexample
  [OpenStep_L07_AdmissiblePerturbation, OpenStep_ConservedDecayingMatter,
    OpenStep_L10_StressAreaBalance, OpenStep_HarmonicGauge, OpenStep_QuasiStaticPotential,
    OpenStep_PressurelessSource, spatialLaplacian, newtonPotential]
assert_statement_coupled gravitySolution_not_convergentArea_of_nonzero_energy
  [ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedEinsteinExistence.gravitySolution, LinearizedAreaIdentity.stdEdgeParam,
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation]
assert_statement_coupled l01_to_l03_meets_dictionary_and_scale_gap
  [twoQubitPair, partialTransposedQubitPair, twoQubitTables, partialTransposeTables,
    ItFromBit.pauliMatrix, SpacetimePointDictionary.coordinatesCausal,
    ItFromBit.pauliHermitian, lorentzInner, ball, ballWeight,
    Pregeometry.AlexandrovZeeman.CausalPrecedes]
assert_statement_coupled l07_mass_and_coupling_underdetermined_by_causal_cone
  [ClassicalWaveModularEnergy.classicalWave,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, linEinstein,
    LinearizedEinsteinExistence.gravitySolution, OpenStep_L07_AdmissiblePerturbation,
    OpenStep_L10_CoherentAreaBalance]

end PhysProof.EntropyToGravityEndToEndChain
