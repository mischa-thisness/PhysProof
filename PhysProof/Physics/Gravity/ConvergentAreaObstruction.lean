import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.EntropyAreaControls
import PhysProof.Physics.Gravity.EntropyToGravityEndToEndChain
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Convergent-Area Gauge Solutions — Choice of coordinates (non-compact gauge breaking harmonic gauge) makes wedge area finite, not finite-area waves; area stays unbounded below; flat 4D linearized gravity, 1/(4G) assumed. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EntropyAreaControls
open PhysProof.EntropyToGravityEndToEndChain
open PhysProof.Physics.QFT.FreeField
open scoped BigOperators ContDiff ComplexConjugate

namespace PhysProof.ConvergentAreaObstruction

section Definitions

def modeVelocity4 (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) : Fin 4 → ℝ :=
  ![onShellEnergy m hm p / m, -(p 0) / m, -(p 1) / m, -(p 2) / m]

def rawUnitMassGauge (u x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  let s := lorentzInner x x
  let w := lorentzInner x u / Real.sqrt s
  (-(2 * Real.sqrt (1 + w ^ 2) / Real.sqrt s)) * (minkowskiMat (d := 4) a a * x a) -
    2 * Real.log (w + Real.sqrt (1 + w ^ 2)) * (minkowskiMat (d := 4) a a * u a)

def smoothUnitMassGauge (u x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  Real.smoothTransition (lorentzInner x x - 1) * rawUnitMassGauge u x a

def smoothDipoleGauge (u : Fin 4 → ℝ) (c : Fin 4) (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  pd c (fun z => smoothUnitMassGauge u z a) x

def monopoleWeight (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (p : PauliJordan.Momentum) : ℝ :=
  2 * Real.pi * G * m * ‖massShellRestrictionFn m hm f p‖ ^ 2

def dipoleWeight (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (j : Fin 3) (p : PauliJordan.Momentum) : ℝ :=
  -(G * m) *
    ((starRingEnd ℂ) (massShellRestrictionFn m hm f p) *
      fderiv ℝ (massShellRestrictionFn m hm f) p (EuclideanSpace.single j (1 : ℝ))).im

def convergentAreaGauge (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  ∫ p : PauliJordan.Momentum,
    (monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) x a +
      ∑ j : Fin 3, dipoleWeight m hm G f j p *
        smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a)
    ∂(massShellMeasure m hm)

def convergentAreaSolution (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearizedAreaIdentity.gaugeTransform
    (LinearizedEinsteinExistence.gravitySolution m hm G f)
    (convergentAreaGauge m hm G f) x

end Definitions

section PrivateGlueHelpers

private theorem admissible_of_existence
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedEinsteinExistence.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation h :=
  ⟨hh.smooth, hh.symm, hh.plane_deriv_decay, hh.ricci_null_hyperplane_integrable⟩

private theorem classicalWave_existence_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    LinearizedEinsteinExistence.classicalWave m hm f =
      ClassicalWaveModularEnergy.classicalWave m hm f := rfl

private theorem classicalWaveStressEnergy_existence_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    LinearizedEinsteinExistence.classicalWaveStressEnergy m hm f =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f := rfl

private theorem integrable_inv_one_add_norm_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private theorem linRiemann_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    linRiemann (fun y => h₁ y + h₂ y) a b c d x =
      linRiemann h₁ a b c d x + linRiemann h₂ a b c d x := by
  rw [linRiemann_formula isOpen_univ (hh₁.add hh₂) (mem_univ x),
    linRiemann_formula isOpen_univ hh₁ (mem_univ x),
    linRiemann_formula isOpen_univ hh₂ (mem_univ x)]
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => (h₁ y + h₂ y) i j)) x =
        pd u (pd v (fun y => h₁ y i j)) x + pd u (pd v (fun y => h₂ y i j)) x := by
    intro u v i j
    have h1 : pd v (fun y => (h₁ y + h₂ y) i j) =
        fun y => pd v (fun z => h₁ z i j) y + pd v (fun z => h₂ z i j) y := by
      ext y
      exact pd_add (hh₁.apply_differentiableAt isOpen_univ (mem_univ y) i j)
        (hh₂.apply_differentiableAt isOpen_univ (mem_univ y) i j) v
    rw [h1, pd_add
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₁ i j) v) (mem_univ x))
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₂ i j) v) (mem_univ x))]
  simp only [hpd2]
  ring

private theorem linRicci_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => h₁ y + h₂ y) b d x = linRicci h₁ b d x + linRicci h₂ b d x := by
  unfold linRicci
  simp only [linRiemann_add hh₁ hh₂, Finset.sum_add_distrib]

private theorem linEinstein_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (fun y => h₁ y + h₂ y) b d x =
      linEinstein h₁ b d x + linEinstein h₂ b d x := by
  unfold linEinstein linScalarCurvature
  simp only [linRicci_add hh₁ hh₂, mul_add, Finset.sum_add_distrib]
  ring

private theorem smooth_pureGauge {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) :
    Smooth Set.univ (LinearizedAreaIdentity.pureGauge ξ) := fun a b =>
  (smooth_pd isOpen_univ (hξ b).contDiffOn a).add (smooth_pd isOpen_univ (hξ a).contDiffOn b)

private theorem gravitySolution_neg_G (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) :
    LinearizedEinsteinExistence.gravitySolution m hm (-G) f x =
      -LinearizedEinsteinExistence.gravitySolution m hm G f x := by
  have hM : LinearizedEinsteinExistence.traceReversedMinus m hm (-G) f =
      fun z => -LinearizedEinsteinExistence.traceReversedMinus m hm G f z := by
    ext z a b
    simp only [LinearizedEinsteinExistence.traceReversedMinus, Matrix.of_apply, Matrix.neg_apply]
    ring
  have hP : LinearizedEinsteinExistence.traceReversedPlus m hm (-G) f =
      fun z => -LinearizedEinsteinExistence.traceReversedPlus m hm G f z := by
    ext z a b
    simp only [LinearizedEinsteinExistence.traceReversedPlus, Matrix.of_apply, Matrix.neg_apply]
    ring
  have hS : LinearizedEinsteinExistence.traceReversedSolution m hm (-G) f =
      fun z => -LinearizedEinsteinExistence.traceReversedSolution m hm G f z := by
    ext z a b
    simp only [LinearizedEinsteinExistence.traceReversedSolution, hM, hP, Matrix.add_apply,
      Matrix.neg_apply]
    ring
  unfold LinearizedEinsteinExistence.gravitySolution traceReversed metricTraceFlat
  rw [hS]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib]
  ring

private theorem pullbackPerturbation_one_eq (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation (1 : PoincareCover) h = h := by
  ext x a b
  have h1 : (1 : PoincareCover).1 = 0 := rfl
  have h2 : sl2c_to_lorentz (1 : PoincareCover).2 = 1 := map_one sl2c_to_lorentz
  simp [LinearizedAreaIdentity.pullbackPerturbation, h1, h2, RestrictedLorentzGroup.one_val]

private theorem smooth_pullbackPerturbation_univ (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h) :
    Smooth Set.univ (LinearizedAreaIdentity.pullbackPerturbation g h) := by
  let Λ := (sl2c_to_lorentz g.2).val
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => Λ *ᵥ z + g.1) :=
    (Matrix.mulVecLin Λ).toContinuousLinearMap.contDiff.add contDiff_const
  intro a b
  have heq : (fun z => LinearizedAreaIdentity.pullbackPerturbation g h z a b) =
      fun z => ∑ α : Fin 4, ∑ β : Fin 4, Λ α a * Λ β b * h (Λ *ᵥ z + g.1) α β := by
    ext z
    simp only [LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [heq]
  exact (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
    contDiff_const.mul ((contDiffOn_univ.1 (hh α β)).comp haff)).contDiffOn

private theorem edgePoint_zero_eq_stdEdge (s : ℝ) (y : Fin 2 → ℝ) :
    LinearizedAreaIdentity.edgePoint 0 s y = LinearizedAreaIdentity.stdEdgeParam s y := by
  ext i
  fin_cases i <;> simp [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdEdgeParam]

private theorem classicalWaveStressEnergy_zero_eq (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x = 0 := by
  have hw : ClassicalWaveModularEnergy.classicalWave m hm 0 = fun _ => 0 := by
    funext z
    unfold ClassicalWaveModularEnergy.classicalWave ClassicalWaveModularEnergy.classicalWaveFourier
    rw [massShellRestrictionFn_zero]
    simp
  ext a b
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
    ClassicalWaveModularEnergy.classicalMassPotential
  rw [hw]
  simp [pd_const]

end PrivateGlueHelpers

section PrivateCompactGaugeAndUnboundedHelpers

private theorem pureGauge_plane_trace_integrable_of_c1_compact
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ 1 (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
  have hpd_cont : ∀ a b : Fin 4, Continuous (pd a (fun z => ξ z b)) := fun a b => by
    have h1 : Continuous (fderiv ℝ (fun z => ξ z b)) := (hξ b).continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hstd_cont : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam 0 y) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
  have htrace_cont : Continuous (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
    unfold LinearizedAreaIdentity.pureGauge
    simp only [Matrix.of_apply]
    exact (((hpd_cont 2 2).add (hpd_cont 2 2)).add
      ((hpd_cont 3 3).add (hpd_cont 3 3))).comp hstd_cont
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.pureGauge ξ (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℝ) R) ?_
    intro y hy
    by_contra hnot
    apply hy
    have hnorm_gt : R < ‖LinearizedAreaIdentity.stdEdgeParam 0 y‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      refine lt_of_lt_of_le hnot ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      fin_cases i
      · simpa [LinearizedAreaIdentity.stdEdgeParam] using
          norm_le_pi_norm (LinearizedAreaIdentity.stdEdgeParam 0 y) 2
      · simpa [LinearizedAreaIdentity.stdEdgeParam] using
          norm_le_pi_norm (LinearizedAreaIdentity.stdEdgeParam 0 y) 3
    have hx_not : LinearizedAreaIdentity.stdEdgeParam 0 y ∉ tsupport ξ := by
      intro hmem
      have hle : ‖LinearizedAreaIdentity.stdEdgeParam 0 y‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      linarith
    have hpd_zero : ∀ a b : Fin 4,
        pd a (fun z => ξ z b) (LinearizedAreaIdentity.stdEdgeParam 0 y) = 0 := fun a b => by
      have hev : (fun z => ξ z b) =ᶠ[𝓝 (LinearizedAreaIdentity.stdEdgeParam 0 y)] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hx_not] with z hz
        have hzb : ξ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hzb]
      unfold pd
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    simp [LinearizedAreaIdentity.pureGauge, hpd_zero]
  exact htrace_cont.integrable_of_hasCompactSupport hcs

private def rot180XYSL2C : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [Matrix.det_fin_two]
    simp⟩

private theorem sl2c_to_lorentz_rot180XY_stdNullVec :
    lorentzAction (sl2c_to_lorentz rot180XYSL2C) LinearizedAreaIdentity.stdNullVec =
      ![1, -1, 0, 0] := by
  have hact0 : ∀ μ : Fin 4, sl2cToLorentzMatrix rot180XYSL2C μ 0 = if μ = 0 then 1 else 0 := by
    intro μ
    fin_cases μ <;>
      (simp only [sl2cToLorentzMatrix, sl2cAct, rot180XYSL2C, toHermitian2, fromHermitian2,
        Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
       simp (config := { decide := true }) only [ite_true, ite_false];
       simp [Complex.star_def]) <;>
      norm_num
  have hact1 : ∀ μ : Fin 4, sl2cToLorentzMatrix rot180XYSL2C μ 1 = if μ = 1 then -1 else 0 := by
    intro μ
    fin_cases μ <;>
      (simp only [sl2cToLorentzMatrix, sl2cAct, rot180XYSL2C, toHermitian2, fromHermitian2,
        Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
       simp (config := { decide := true }) only [ite_true, ite_false];
       simp [Complex.star_def]) <;>
      norm_num
  ext i
  change (sl2cToLorentzMatrix rot180XYSL2C *ᵥ LinearizedAreaIdentity.stdNullVec) i = _
  simp only [LinearizedAreaIdentity.stdNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero,
    hact0, hact1]
  fin_cases i <;> norm_num

private theorem quad_classicalWaveStressEnergy_null
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x k : MinkowskiSpace)
    (hk : lorentzInner k k = 0) :
    quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k =
      (∑ μ : Fin 4, k μ * pd μ (ClassicalWaveModularEnergy.classicalWave m hm f) x) ^ 2 := by
  have hη : quad (minkowskiMat (d := 4)) k k = 0 := by
    rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
    exact hk
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy
  have hquad : quad (Matrix.of fun μ ν =>
      pd μ (ClassicalWaveModularEnergy.classicalWave m hm f) x *
        pd ν (ClassicalWaveModularEnergy.classicalWave m hm f) x -
      minkowskiMat (d := 4) μ ν *
        (scalarKinetic (fun _ => minkowskiMat (d := 4))
            (ClassicalWaveModularEnergy.classicalWave m hm f) x +
          ClassicalWaveModularEnergy.classicalMassPotential m
            (ClassicalWaveModularEnergy.classicalWave m hm f x))) k k =
      (∑ μ : Fin 4, k μ * pd μ (ClassicalWaveModularEnergy.classicalWave m hm f) x) ^ 2 -
        (scalarKinetic (fun _ => minkowskiMat (d := 4))
            (ClassicalWaveModularEnergy.classicalWave m hm f) x +
          ClassicalWaveModularEnergy.classicalMassPotential m
            (ClassicalWaveModularEnergy.classicalWave m hm f x)) *
        quad (minkowskiMat (d := 4)) k k := by
    simp only [quad, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four]
    ring
  rw [hquad, hη, mul_zero, sub_zero]

private theorem exists_frame_pos_second_deriv_wedgeArakiEntropy
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ∃ g : PoincareCover,
      0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) 0 := by
  by_contra hall
  push Not at hall
  have hzero_all : ∀ g : PoincareCover,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) 0 = 0 := by
    intro g
    have hnn := (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g 0).2.2.2.2
    linarith [hall g]
  have hquad_zero : ∀ (g : PoincareCover),
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f g.1)
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) = 0 := by
    intro g
    have hEq := (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g 0).2.2.2.1
    rw [hzero_all g] at hEq
    have hint0 : (∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = 0 := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hEq.symm).resolve_left h2pi
    have hkn : lorentzInner (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) = 0 :=
      (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1
    let F : (Fin 2 → ℝ) → ℝ := fun y =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g 0 y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)
    have hF_nn : ∀ y : Fin 2 → ℝ, 0 ≤ F y := fun y => by
      dsimp only [F]
      rw [quad_classicalWaveStressEnergy_null m hm f _ _ hkn]
      exact sq_nonneg _
    have hF_cont : Continuous F := by
      have hT_sm := ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f
      have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam 0 y) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
      have haff : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.poincareEdgeParam g 0 y) :=
        ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
          continuous_const
      have hq : F = fun y => ∑ a : Fin 4, ∑ b : Fin 4,
          LinearizedAreaIdentity.poincareNullDir g a *
            (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
              (LinearizedAreaIdentity.poincareEdgeParam g 0 y) a b *
              LinearizedAreaIdentity.poincareNullDir g b) := by
        funext y
        simp only [F, quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hq]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact continuous_const.mul
        (((continuousOn_univ.mp (hT_sm a b).continuousOn).comp haff).mul continuous_const)
    have hF_int : Integrable F :=
      (EntropyToGravityEndToEndChain.link1_vacuum_coherent_entropy_to_stress_balance
        hm 1 0 f).1.2.2.2.2.1 g
    have hF0 : F 0 = 0 := by
      by_contra hne
      have hpos : 0 < F 0 := lt_of_le_of_ne (hF_nn 0) (Ne.symm hne)
      have hopen : IsOpen (Function.support F) := isOpen_ne_fun hF_cont continuous_const
      have hsupp_pos : 0 < volume (Function.support F) := hopen.measure_pos volume ⟨0, hpos.ne'⟩
      have hint_pos : 0 < ∫ y : Fin 2 → ℝ, F y :=
        (integral_pos_iff_support_of_nonneg hF_nn hF_int).mpr hsupp_pos
      linarith
    have hedge0 : LinearizedAreaIdentity.poincareEdgeParam g 0 0 = g.1 := by
      unfold LinearizedAreaIdentity.poincareEdgeParam LinearizedAreaIdentity.stdEdgeParam
        lorentzAction
      have hz : (![0, 0, (0 : Fin 2 → ℝ) 0, (0 : Fin 2 → ℝ) 1] : Fin 4 → ℝ) = 0 := by
        ext i; fin_cases i <;> simp
      rw [hz, Matrix.mulVec_zero, zero_add]
    simpa only [F, hedge0] using hF0
  have hstat : ∀ x : MinkowskiSpace, pd 0 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0 := by
    intro x
    have h1 := hquad_zero (x, 1)
    have h2 := hquad_zero (x, rot180XYSL2C)
    have hk1 : LinearizedAreaIdentity.poincareNullDir (x, 1) = ![1, 1, 0, 0] := by
      unfold LinearizedAreaIdentity.poincareNullDir LinearizedAreaIdentity.stdNullVec lorentzAction
      rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    have hk2 : LinearizedAreaIdentity.poincareNullDir (x, rot180XYSL2C) = ![1, -1, 0, 0] :=
      sl2c_to_lorentz_rot180XY_stdNullVec
    have hln1 : lorentzInner (![1, 1, 0, 0] : Fin 4 → ℝ) ![1, 1, 0, 0] = 0 := by
      simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    have hln2 : lorentzInner (![1, -1, 0, 0] : Fin 4 → ℝ) ![1, -1, 0, 0] = 0 := by
      simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hk1, quad_classicalWaveStressEnergy_null m hm f x _ hln1] at h1
    rw [hk2, quad_classicalWaveStressEnergy_null m hm f x _ hln2] at h2
    have ha : ∑ μ : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℝ) μ *
        pd μ (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0 := sq_eq_zero_iff.mp h1
    have hb : ∑ μ : Fin 4, (![1, -1, 0, 0] : Fin 4 → ℝ) μ *
        pd μ (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0 := sq_eq_zero_iff.mp h2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_mul, zero_mul, add_zero] at ha hb
    linarith
  obtain ⟨x, hx⟩ := hE
  have hTz := (EntropyToGravityEndToEndChain.static_coherent_wave_vanishes hm f hstat).2 x
  rw [hTz] at hx
  simp at hx

private theorem hasDerivAt_poincareFirstOrderArea_of_convergent
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h)
    (g : PoincareCover) (s : ℝ) :
    DifferentiableAt ℝ (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g) s := by
  have hpb_smooth := smooth_pullbackPerturbation_univ g hh.admissible.smooth
  let F : (Fin 4 → ℝ) → ℝ := fun z =>
    LinearizedAreaIdentity.pullbackPerturbation g h z 2 2 +
      LinearizedAreaIdentity.pullbackPerturbation g h z 3 3
  have hF_smooth : ContDiff ℝ ∞ F :=
    (contDiffOn_univ.1 (hpb_smooth 2 2)).add (contDiffOn_univ.1 (hpb_smooth 3 3))
  obtain ⟨δ, B₁, _, hδ, hB₁, _, hdom1, _⟩ := hh.plane_area_deriv_dominated g s
  have hint0 : Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) := by
    simpa only [edgePoint_zero_eq_stdEdge] using hh.plane_area_integrable g s
  have hnd1 : ∀ τ ∈ Set.Ioo (s - δ) (s + δ), ∀ y : Fin 2 → ℝ,
      |LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 τ y)| ≤ B₁ y := by
    intro τ hτ y
    have h1 := hdom1 τ hτ y
    have hderiv_eq : deriv (fun r => F (LinearizedAreaIdentity.stdEdgeParam r y)) τ =
        LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 τ y) := by
      have hstd : (fun r => F (LinearizedAreaIdentity.stdEdgeParam r y)) =
          fun r => F (LinearizedAreaIdentity.edgePoint 0 r y) :=
        funext fun r => congrArg F (edgePoint_zero_eq_stdEdge r y).symm
      rw [hstd]
      have hhd : HasDerivAt (fun r => F (LinearizedAreaIdentity.edgePoint 0 r y))
          (LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 τ y)) τ := by
        have hlin : HasDerivAt (fun r => LinearizedAreaIdentity.edgePoint 0 r y)
            LinearizedAreaIdentity.stdNullVec τ := by
          rw [hasDerivAt_pi]
          intro i
          fin_cases i
          · simpa [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdNullVec] using
              (hasDerivAt_id τ).const_add (0 : ℝ)
          · simpa [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdNullVec] using
              (hasDerivAt_id τ).const_add (0 : ℝ)
          · simpa [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_const τ ((0 : Fin 4 → ℝ) 2 + y 0)
          · simpa [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_const τ ((0 : Fin 4 → ℝ) 3 + y 1)
        have hcomp := (hF_smooth.differentiable (by simp)
          (LinearizedAreaIdentity.edgePoint 0 τ y)).hasFDerivAt.comp_hasDerivAt τ hlin
        have hvec : LinearizedAreaIdentity.stdNullVec =
            Pi.single (0 : Fin 4) (1 : ℝ) + Pi.single (1 : Fin 4) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
        have hval : (fderiv ℝ F (LinearizedAreaIdentity.edgePoint 0 τ y))
            LinearizedAreaIdentity.stdNullVec =
            LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 τ y) := by
          rw [hvec, map_add]
          rfl
        rw [hval] at hcomp
        exact hcomp
      exact hhd.deriv
    rwa [← hderiv_eq]
  have hd := LinearizedAreaIdentity.hasDerivAt_firstOrderArea hpb_smooth 0 hint0 hB₁ hnd1 s
    ⟨by linarith, by linarith⟩
  exact hd.differentiableAt

private theorem unbounded_below_of_strictly_concave_at_zero
    {A : ℝ → ℝ}
    (hA_diff : ∀ s : ℝ, DifferentiableAt ℝ A s)
    (hA'_diff : ∀ s : ℝ, DifferentiableAt ℝ (deriv A) s)
    (hA''_nonpos : ∀ s : ℝ, deriv (deriv A) s ≤ 0)
    (hA''_neg0 : deriv (deriv A) 0 < 0) :
    ∀ B : ℝ, ∃ s : ℝ, A s < B := by
  have hA'_anti : Antitone (deriv A) :=
    antitone_of_deriv_nonpos (fun s => hA'_diff s) hA''_nonpos
  have hlt : ∃ δ : ℝ, 0 < δ ∧ deriv A δ < deriv A 0 := by
    have hlim := (hA'_diff 0).hasDerivAt.tendsto_slope_zero_right
    have hIio : Set.Iio (0 : ℝ) ∈ 𝓝 (deriv (deriv A) 0) := isOpen_Iio.mem_nhds hA''_neg0
    have hev := hlim.eventually hIio
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    refine ⟨r / 2, half_pos hr_pos, ?_⟩
    have hmem : r / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hr_pos
    have hdist : dist (r / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
      linarith
    have hneg : (r / 2)⁻¹ • (deriv A (0 + r / 2) - deriv A 0) < 0 := hr hdist hmem
    rw [zero_add, smul_eq_mul] at hneg
    have hinv_pos : 0 < (r / 2)⁻¹ := inv_pos.mpr (half_pos hr_pos)
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hlt
  intro B
  by_cases hneg : deriv A δ < 0
  · let t : ℝ := max 0 ((B - A δ - 1) / deriv A δ)
    have ht_nn : 0 ≤ t := le_max_left _ _
    refine ⟨δ + t, ?_⟩
    have hmvt : A (δ + t) - A δ ≤ deriv A δ * t := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope A (by linarith : δ < δ + t)
          (fun x _ => (hA_diff x).continuousAt.continuousWithinAt)
          (fun x _ => (hA_diff x).differentiableWithinAt)
        have hcle : deriv A c ≤ deriv A δ := hA'_anti hc_mem.1.le
        have hsub : A (δ + t) - A δ = deriv A c * t := by
          have h1 : (A (δ + t) - A δ) / (δ + t - δ) = deriv A c := hc_eq.symm
          rw [add_sub_cancel_left] at h1
          exact (div_eq_iff ht_pos.ne').mp h1
        rw [hsub]
        exact mul_le_mul_of_nonneg_right hcle ht_pos.le
    have htle : (B - A δ - 1) / deriv A δ ≤ t := le_max_right _ _
    have hmul : deriv A δ * t ≤ B - A δ - 1 := by
      have := mul_le_mul_of_nonpos_left htle hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at this
    linarith
  · have hpos0 : 0 < deriv A 0 := by linarith
    let t : ℝ := max 0 ((A 0 - B + 1) / deriv A 0)
    have ht_nn : 0 ≤ t := le_max_left _ _
    refine ⟨-t, ?_⟩
    have hmvt : A 0 - A (-t) ≥ deriv A 0 * t := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope A (by linarith : -t < 0)
          (fun x _ => (hA_diff x).continuousAt.continuousWithinAt)
          (fun x _ => (hA_diff x).differentiableWithinAt)
        have hcge : deriv A 0 ≤ deriv A c := hA'_anti hc_mem.2.le
        have hsub : A 0 - A (-t) = deriv A c * t := by
          have h1 : (A 0 - A (-t)) / (0 - -t) = deriv A c := hc_eq.symm
          rw [sub_neg_eq_add, zero_add] at h1
          exact (div_eq_iff ht_pos.ne').mp h1
        rw [hsub]
        exact mul_le_mul_of_nonneg_right hcge ht_pos.le
    have htle : (A 0 - B + 1) / deriv A 0 ≤ t := le_max_right _ _
    have hmul : A 0 - B + 1 ≤ deriv A 0 * t := by
      have := mul_le_mul_of_nonneg_left htle hpos0.le
      rwa [mul_div_cancel₀ _ hpos0.ne'] at this
    linarith

end PrivateCompactGaugeAndUnboundedHelpers

section PrivateVacuumGWHelpers

private def gwPhaseLoc (u : Fin 4 → ℝ) (k : PauliJordan.Momentum) : ℝ :=
  2 * Real.pi * (u 0 * ‖k‖ + u 1 * k 0 + u 2 * k 1 + u 3 * k 2)

private def gwGradLoc (u : Fin 4 → ℝ) (j : Fin 3) (k : PauliJordan.Momentum) : ℝ :=
  2 * Real.pi * (u 0 * (k j / ‖k‖) + u j.succ)

private def gwGradNormSqLoc (u : Fin 4 → ℝ) (k : PauliJordan.Momentum) : ℝ :=
  ∑ j : Fin 3, (gwGradLoc u j k) ^ 2

private def gwVecFieldLoc (u : Fin 4 → ℝ) (j : Fin 3) (k : PauliJordan.Momentum) : ℝ :=
  gwGradLoc u j k / gwGradNormSqLoc u k

private def gwIBPStepParam (F : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ) :
    (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ :=
  fun p => -∑ j : Fin 3,
    fderiv ℝ (fun q => F (p.1, q) * (gwVecFieldLoc p.1.2 j q : ℂ)) p.2
      (EuclideanSpace.single j (1 : ℝ))

private theorem norm_ge_one_of_mem_closedBall_gwCenterLoc {k : PauliJordan.Momentum}
    (hk : k ∈ Metric.closedBall gwCenter 1) : 1 ≤ ‖k‖ := by
  have hdist : ‖k - gwCenter‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hk
  have hc : ‖gwCenter‖ = 2 := by
    have hsq : ‖gwCenter‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, gwCenter]
      norm_num
    nlinarith [norm_nonneg gwCenter]
  have htri : ‖gwCenter‖ ≤ ‖k‖ + ‖k - gwCenter‖ := by
    calc ‖gwCenter‖ = ‖k - (k - gwCenter)‖ := by abel_nf
      _ ≤ ‖k‖ + ‖k - gwCenter‖ := norm_sub_le _ _
  linarith

private theorem gwGradNormSqLoc_pos_of_spacelike {u : Fin 4 → ℝ}
    (hu : 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2)
    {k : PauliJordan.Momentum} (hk : k ≠ 0) :
    0 < gwGradNormSqLoc u k := by
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let s : ℝ := u 1 * (k 0 / ‖k‖) + u 2 * (k 1 / ‖k‖) + u 3 * (k 2 / ‖k‖)
  have hunit : (k 0 / ‖k‖) ^ 2 + (k 1 / ‖k‖) ^ 2 + (k 2 / ‖k‖) ^ 2 = 1 := by
    have hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = ‖k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hne : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 hkn.ne'
    calc (k 0 / ‖k‖) ^ 2 + (k 1 / ‖k‖) ^ 2 + (k 2 / ‖k‖) ^ 2
        = (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / ‖k‖ ^ 2 := by ring
      _ = ‖k‖ ^ 2 / ‖k‖ ^ 2 := by rw [hsq]
      _ = 1 := div_self hne
  have hcs : s ^ 2 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    have hdiff : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) *
          ((k 0 / ‖k‖) ^ 2 + (k 1 / ‖k‖) ^ 2 + (k 2 / ‖k‖) ^ 2) - s ^ 2 =
        (u 1 * (k 1 / ‖k‖) - u 2 * (k 0 / ‖k‖)) ^ 2 +
        (u 1 * (k 2 / ‖k‖) - u 3 * (k 0 / ‖k‖)) ^ 2 +
        (u 2 * (k 2 / ‖k‖) - u 3 * (k 1 / ‖k‖)) ^ 2 := by
      dsimp only [s]; ring
    rw [hunit, mul_one] at hdiff
    nlinarith [sq_nonneg (u 1 * (k 1 / ‖k‖) - u 2 * (k 0 / ‖k‖)),
      sq_nonneg (u 1 * (k 2 / ‖k‖) - u 3 * (k 0 / ‖k‖)),
      sq_nonneg (u 2 * (k 2 / ‖k‖) - u 3 * (k 1 / ‖k‖))]
  have hexp : gwGradNormSqLoc u k =
      (2 * Real.pi) ^ 2 * (u 0 ^ 2 + 2 * u 0 * s + (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) := by
    unfold gwGradNormSqLoc gwGradLoc
    rw [Fin.sum_univ_three]
    have h1 : (u 0 * (k 0 / ‖k‖) + u 1) ^ 2 + (u 0 * (k 1 / ‖k‖) + u 2) ^ 2 +
          (u 0 * (k 2 / ‖k‖) + u 3) ^ 2 =
        u 0 ^ 2 * ((k 0 / ‖k‖) ^ 2 + (k 1 / ‖k‖) ^ 2 + (k 2 / ‖k‖) ^ 2) +
          2 * u 0 * s + (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      dsimp only [s]; ring
    calc (2 * Real.pi * (u 0 * (k 0 / ‖k‖) + u 1)) ^ 2 +
          (2 * Real.pi * (u 0 * (k 1 / ‖k‖) + u 2)) ^ 2 +
          (2 * Real.pi * (u 0 * (k 2 / ‖k‖) + u 3)) ^ 2
        = (2 * Real.pi) ^ 2 * ((u 0 * (k 0 / ‖k‖) + u 1) ^ 2 +
            (u 0 * (k 1 / ‖k‖) + u 2) ^ 2 + (u 0 * (k 2 / ‖k‖) + u 3) ^ 2) := by ring
      _ = (2 * Real.pi) ^ 2 * (u 0 ^ 2 + 2 * u 0 * s + (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) := by
          rw [h1, hunit, mul_one]
  rw [hexp]
  have hpi : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hinner : 0 < u 0 ^ 2 + 2 * u 0 * s + (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    have hcomp : u 0 ^ 2 + 2 * u 0 * s + s ^ 2 = (u 0 + s) ^ 2 := by ring
    have hsqrt : |s| ≤ Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have hgt : |u 0| < Real.sqrt (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    nlinarith [sq_nonneg (u 0 + s), sq_abs (u 0), sq_abs s,
      Real.sq_sqrt (by linarith [sq_nonneg (u 0)] : 0 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)]
  exact mul_pos hpi hinner

private theorem gwGradLoc_smoothOn
    (U : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum))
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
      gwGradLoc p.1.2 j p.2) U := by
  unfold gwGradLoc
  refine contDiffOn_const.mul (ContDiffOn.add ?_ ?_)
  · have h0 : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => p.1.2 0) U :=
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff.contDiffOn
    have hkj : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => p.2 j) U :=
      ((EuclideanSpace.proj j : PauliJordan.Momentum →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff.contDiffOn
    have hkn : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => ‖p.2‖) U := by
      intro p hp
      have h1 : ContDiffAt ℝ ∞ (fun k : PauliJordan.Momentum => ‖k‖) p.2 :=
        contDiffAt_norm ℝ (hU_sub p hp).1
      exact (h1.comp p contDiffAt_snd).contDiffWithinAt
    exact h0.mul (hkj.div hkn fun p hp => (norm_pos_iff.mpr (hU_sub p hp).1).ne')
  · exact (((ContinuousLinearMap.proj (R := ℝ) j.succ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff.contDiffOn

private theorem gwVecFieldLoc_smoothOn
    (U : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum))
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
      (gwVecFieldLoc p.1.2 j p.2 : ℂ)) U := by
  have hD : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
      gwGradNormSqLoc p.1.2 p.2) U := by
    unfold gwGradNormSqLoc
    exact ContDiffOn.sum fun i _ => (gwGradLoc_smoothOn U hU_sub i).pow 2
  have hV : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
      gwVecFieldLoc p.1.2 j p.2) U :=
    (gwGradLoc_smoothOn U hU_sub j).div hD fun p hp => (hU_sub p hp).2.ne'
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hV

private theorem gwIBPStepParam_smooth_and_supp
    (U : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum))
    (hU_open : IsOpen U)
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2)
    (F : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_supp : ∀ θ k, k ∉ Metric.closedBall gwCenter 1 → F (θ, k) = 0) :
    ContDiffOn ℝ ∞ (gwIBPStepParam F) U ∧
    (∀ θ k, k ∉ Metric.closedBall gwCenter 1 → gwIBPStepParam F (θ, k) = 0) := by
  constructor
  · unfold gwIBPStepParam
    refine ContDiffOn.neg (ContDiffOn.sum fun j _ => ?_)
    let G : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ :=
      fun p => F p * (gwVecFieldLoc p.1.2 j p.2 : ℂ)
    have hG_sm : ContDiffOn ℝ ∞ G U := hF_smooth.mul (gwVecFieldLoc_smoothOn U hU_sub j)
    let dir : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum := (0, EuclideanSpace.single j (1 : ℝ))
    have hfd_sm : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p dir) U :=
      (hG_sm.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
    refine hfd_sm.congr fun p hp => ?_
    have hdiffG : DifferentiableAt ℝ G p := hG_sm.differentiableOn (by simp) |>.differentiableAt
      (hU_open.mem_nhds hp)
    have hcomp := hdiffG.hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    change HasFDerivAt (fun q : PauliJordan.Momentum => G (p.1, q)) _ p.2 at hcomp
    rw [hcomp.fderiv]
    rfl
  · intro θ k hk
    unfold gwIBPStepParam
    have hzero : ∀ j : Fin 3,
        fderiv ℝ (fun q => F (θ, q) * (gwVecFieldLoc θ.2 j q : ℂ)) k
          (EuclideanSpace.single j (1 : ℝ)) = 0 := fun j => by
      have hev : (fun q => F (θ, q) * (gwVecFieldLoc θ.2 j q : ℂ)) =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        simp [hF_supp θ q hq]
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    simp [hzero]

private theorem fderiv_gwPhaseLoc_single (u : Fin 4 → ℝ) {k : PauliJordan.Momentum}
    (hk : k ≠ 0) (j : Fin 3) :
    DifferentiableAt ℝ (gwPhaseLoc u) k ∧
      fderiv ℝ (gwPhaseLoc u) k (EuclideanSpace.single j (1 : ℝ)) = gwGradLoc u j k := by
  have hnorm_sq : ∀ q : PauliJordan.Momentum, ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := fun q => by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hnorm_fd : HasFDerivAt (fun q : PauliJordan.Momentum => ‖q‖)
      ((2 * ‖k‖)⁻¹ • ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
        (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
        (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ))) k := by
    have hp : ∀ i : Fin 3, HasFDerivAt (fun q : PauliJordan.Momentum => q i ^ 2)
        ((2 * k i) • (EuclideanSpace.proj i : PauliJordan.Momentum →L[ℝ] ℝ)) k := fun i => by
      have h1 := ((EuclideanSpace.proj i : PauliJordan.Momentum →L[ℝ] ℝ).hasFDerivAt (x := k)).pow 2
      simpa [pow_one, mul_comm, smul_smul] using h1
    have hsq : HasFDerivAt (fun q : PauliJordan.Momentum => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
        ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
          (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
          (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ)) k :=
      ((hp 0).add (hp 1)).add (hp 2)
    have hne : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≠ 0 := by
      rw [← hnorm_sq]
      exact pow_ne_zero 2 (norm_pos_iff.mpr hk).ne'
    have hcomp := (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt k hsq
    change HasFDerivAt (fun q : PauliJordan.Momentum =>
      Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) _ k at hcomp
    have hfun : (fun q : PauliJordan.Momentum => Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) =
        fun q => ‖q‖ := by
      funext q
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg q)]
    rw [hfun] at hcomp
    have hval : Real.sqrt (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) = ‖k‖ := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg k)]
    rw [hval, one_div] at hcomp
    exact hcomp
  have hL : HasFDerivAt (gwPhaseLoc u)
      ((2 * Real.pi) • (u 0 • ((2 * ‖k‖)⁻¹ •
          ((2 * k 0) • (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
           (2 * k 1) • (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
           (2 * k 2) • (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ))) +
        u 1 • (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
        u 2 • (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ) +
        u 3 • (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ))) k := by
    unfold gwPhaseLoc
    exact ((((hnorm_fd.const_mul (u 0)).add
      ((EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul
        (u 1))).add
      ((EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul
        (u 2))).add
      ((EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).hasFDerivAt.const_mul
        (u 3))).const_mul (2 * Real.pi)
  refine ⟨hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  unfold gwGradLoc
  have hkn : ‖k‖ ≠ 0 := (norm_pos_iff.mpr hk).ne'
  fin_cases j <;>
    (simp [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; field_simp [hkn])

private theorem gwIBPStepParam_integral
    (θ : ℝ × (Fin 4 → ℝ))
    (hu : 1 ≤ θ.2 1 ^ 2 + θ.2 2 ^ 2 + θ.2 3 ^ 2 - θ.2 0 ^ 2)
    (r : ℝ) (hr : 0 < r)
    (U : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum))
    (hU_open : IsOpen U)
    (hU_mem : ∀ k ∈ Metric.closedBall gwCenter 1, (θ, k) ∈ U)
    (hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2)
    (F : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_supp : ∀ θ' k, k ∉ Metric.closedBall gwCenter 1 → F (θ', k) = 0) :
    (∫ k : PauliJordan.Momentum,
        F (θ, k) * Complex.exp ((r * gwPhaseLoc θ.2 k : ℝ) * Complex.I)) =
      ((r : ℂ) * Complex.I)⁻¹ *
        ∫ k : PauliJordan.Momentum,
          gwIBPStepParam F (θ, k) * Complex.exp ((r * gwPhaseLoc θ.2 k : ℝ) * Complex.I) := by
  let expPh : PauliJordan.Momentum → ℂ := fun k =>
    Complex.exp ((r * gwPhaseLoc θ.2 k : ℝ) * Complex.I)
  have hph_cont : Continuous (gwPhaseLoc θ.2) := by
    unfold gwPhaseLoc
    exact continuous_const.mul
      ((((continuous_const.mul continuous_norm).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hexp_cont : Continuous expPh :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hph_cont)).mul continuous_const)
  have hexp_fd : ∀ {k : PauliJordan.Momentum}, k ≠ 0 → ∀ j : Fin 3,
      DifferentiableAt ℝ expPh k ∧
      fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) =
        ((r : ℂ) * Complex.I) * (gwGradLoc θ.2 j k : ℂ) * expPh k := by
    intro k hk j
    obtain ⟨hph_diff, hph_val⟩ := fderiv_gwPhaseLoc_single θ.2 hk j
    have h1 : HasFDerivAt (fun q : PauliJordan.Momentum =>
          ((r * gwPhaseLoc θ.2 q : ℝ) : ℂ) * Complex.I)
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
          Complex.ofRealCLM).comp (r • fderiv ℝ (gwPhaseLoc θ.2) k)) k := by
      have hlin : HasFDerivAt (fun t : ℝ => (t : ℂ) * Complex.I)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp Complex.ofRealCLM)
          (r * gwPhaseLoc θ.2 k) := by
        have he : (fun t : ℝ => (t : ℂ) * Complex.I) =
            fun t => ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
              Complex.ofRealCLM) t := by
          funext t; simp [ContinuousLinearMap.smulRight_apply]
        rw [he]
        exact ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) Complex.I).comp
          Complex.ofRealCLM).hasFDerivAt
      exact hlin.comp k (hph_diff.hasFDerivAt.const_mul r)
    have h2 := ((Complex.hasDerivAt_exp
      (((r * gwPhaseLoc θ.2 k : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp k h1
    change HasFDerivAt expPh _ k at h2
    refine ⟨h2.differentiableAt, ?_⟩
    rw [h2.fderiv]
    simp [Complex.real_smul, hph_val, expPh]
    ring
  have hV_smooth := gwVecFieldLoc_smoothOn U hU_sub
  have hf_props : ∀ j : Fin 3,
      let f_j : PauliJordan.Momentum → ℂ := fun k => F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)
      ContDiff ℝ ∞ f_j ∧ HasCompactSupport f_j ∧
      Continuous (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) ∧
      HasCompactSupport (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) ∧
      Integrable (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) volume := by
    intro j
    let f_j : PauliJordan.Momentum → ℂ := fun k => F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)
    have hf_supp_j : ∀ k, k ∉ Metric.closedBall gwCenter 1 → f_j k = 0 := fun k hk => by
      simp [f_j, hF_supp θ k hk]
    have hf_smooth_j : ContDiff ℝ ∞ f_j := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · exact ((hF_smooth.mul (hV_smooth j)).contDiffAt
          (hU_open.mem_nhds (hU_mem k hk))).comp k (contDiffAt_const.prodMk contDiffAt_id)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        exact hf_supp_j q hq
    have hf_cs : HasCompactSupport f_j :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1)
        (fun k hk => by by_contra hnot; exact hk (hf_supp_j k hnot))
    have hf'_cont : Continuous (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) :=
      (hf_smooth_j.continuous_fderiv (by simp)).clm_apply continuous_const
    have hf'_cs : HasCompactSupport (fun k => fderiv ℝ f_j k (EuclideanSpace.single j (1 : ℝ))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1) ?_
      intro k hk
      by_contra hnot
      apply hk
      have hev : f_j =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hnot] with q hq
        exact hf_supp_j q hq
      dsimp only
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    have hfg' : Integrable (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)))
        volume := by
      have heq : (fun k => f_j k * fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
          fun k => f_j k * (((r : ℂ) * Complex.I) * (gwGradLoc θ.2 j k : ℂ) * expPh k) := by
        funext k
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · rw [(hexp_fd (hU_sub (θ, k) (hU_mem k hk)).1 j).2]
        · simp [hf_supp_j k hk]
      rw [heq]
      have hcont : Continuous (fun k =>
          f_j k * (((r : ℂ) * Complex.I) * (gwGradLoc θ.2 j k : ℂ) * expPh k)) := by
        rw [continuous_iff_continuousAt]
        intro k
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · have hk0 : k ≠ 0 := (hU_sub (θ, k) (hU_mem k hk)).1
          have hg_at : ContinuousAt (fun q => gwGradLoc θ.2 j q) k := by
            unfold gwGradLoc
            exact continuousAt_const.mul ((continuousAt_const.mul
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).continuousAt.div
                continuous_norm.continuousAt (norm_pos_iff.mpr hk0).ne'))).add
              continuousAt_const)
          exact hf_smooth_j.continuous.continuousAt.mul
            ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hg_at)).mul
              hexp_cont.continuousAt)
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
          simp [hf_supp_j q hq]
      exact hcont.integrable_of_hasCompactSupport hf_cs.mul_right
    exact ⟨hf_smooth_j, hf_cs, hf'_cont, hf'_cs, hfg'⟩
  have hibp_j : ∀ j : Fin 3,
      (∫ k : PauliJordan.Momentum,
          (F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
        -(∫ k : PauliJordan.Momentum,
          fderiv ℝ (fun q => F (θ, q) * (gwVecFieldLoc θ.2 j q : ℂ)) k
            (EuclideanSpace.single j (1 : ℝ)) * expPh k) := by
    intro j
    obtain ⟨hf_sm, hf_cs, hf'_cont, hf'_cs, hfg'⟩ := hf_props j
    have hf_tsupp : tsupport (fun k => F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) ⊆
        Metric.closedBall gwCenter 1 :=
      closure_minimal (fun k hk => by by_contra hnot; exact hk (by simp [hF_supp θ k hnot]))
        Metric.isClosed_closedBall
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hf'_cont.mul hexp_cont).integrable_of_hasCompactSupport hf'_cs.mul_right)
      hfg'
      ((hf_sm.continuous.mul hexp_cont).integrable_of_hasCompactSupport hf_cs.mul_right)
      (fun k _ => hf_sm.differentiable (by simp) k)
      (fun k hk => (hexp_fd (hU_sub (θ, k) (hU_mem k (hf_tsupp hk))).1 j).1)
  have hpoint : ∀ k : PauliJordan.Momentum,
      F (θ, k) * expPh k =
        ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, (F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) := by
    intro k
    by_cases hk : k ∈ Metric.closedBall gwCenter 1
    · have hk0 : k ≠ 0 := (hU_sub (θ, k) (hU_mem k hk)).1
      have hD_ne : (gwGradNormSqLoc θ.2 k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (gwGradNormSqLoc_pos_of_spacelike hu hk0).ne'
      have hrI_ne : ((r : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
      have hsum_one : ∑ j : Fin 3, (gwVecFieldLoc θ.2 j k : ℂ) * (gwGradLoc θ.2 j k : ℂ) = 1 := by
        unfold gwVecFieldLoc
        have h1 : (∑ j : Fin 3, ((gwGradLoc θ.2 j k / gwGradNormSqLoc θ.2 k : ℝ) : ℂ) *
              (gwGradLoc θ.2 j k : ℂ)) =
            ((∑ j : Fin 3, (gwGradLoc θ.2 j k) ^ 2 : ℝ) : ℂ) / (gwGradNormSqLoc θ.2 k : ℂ) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        exact div_self hD_ne
      have hrew : (∑ j : Fin 3, (F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ))) =
          ((r : ℂ) * Complex.I) * (F (θ, k) * expPh k) *
            ∑ j : Fin 3, (gwVecFieldLoc θ.2 j k : ℂ) * (gwGradLoc θ.2 j k : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hexp_fd hk0 j).2]
        ring
      rw [hrew, hsum_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hrI_ne, one_mul]
    · simp [hF_supp θ k hk]
  calc (∫ k : PauliJordan.Momentum, F (θ, k) * expPh k)
      = ∫ k : PauliJordan.Momentum, ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, (F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          ∑ j : Fin 3, ∫ k : PauliJordan.Momentum, (F (θ, k) * (gwVecFieldLoc θ.2 j k : ℂ)) *
            fderiv ℝ expPh k (EuclideanSpace.single j (1 : ℝ)) := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => (hf_props j).2.2.2.2]
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          -(∑ j : Fin 3, ∫ k : PauliJordan.Momentum,
            fderiv ℝ (fun q => F (θ, q) * (gwVecFieldLoc θ.2 j q : ℂ)) k
              (EuclideanSpace.single j (1 : ℝ)) * expPh k) := by
        simp_rw [hibp_j, Finset.sum_neg_distrib]
    _ = ((r : ℂ) * Complex.I)⁻¹ *
          ∫ k : PauliJordan.Momentum, gwIBPStepParam F (θ, k) * expPh k := by
        congr 1
        have hterm_int : ∀ j : Fin 3, Integrable (fun k : PauliJordan.Momentum =>
            fderiv ℝ (fun q => F (θ, q) * (gwVecFieldLoc θ.2 j q : ℂ)) k
              (EuclideanSpace.single j (1 : ℝ)) * expPh k) volume := fun j =>
          ((hf_props j).2.2.1.mul hexp_cont).integrable_of_hasCompactSupport
            (hf_props j).2.2.2.1.mul_right
        rw [← integral_finsetSum Finset.univ fun j _ => hterm_int j, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        unfold gwIBPStepParam
        simp only [neg_mul, Finset.sum_mul]

private theorem gw_oscInt_plane_decay_uniform_s (g : PoincareCover) (s₀ : ℝ)
    (a : PauliJordan.Momentum → ℂ) (ha_smooth : ContDiff ℝ ∞ a)
    (ha_supp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → a k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      ‖∫ k : PauliJordan.Momentum, a k *
        Complex.exp ((∑ μ : Fin 4,
          LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ ≤
        C / (1 + ‖y‖) ^ 3 := by
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.2
  let x0 : ℝ → Fin 4 → ℝ := fun s => lorentzAction Λ ![s, s, 0, 0] + g.1
  let M : ℝ := 1 + ∑ μ : Fin 4, (|Λ.val μ 2| + |Λ.val μ 3|)
  let S : Set (Fin 4 → ℝ) :=
    {u : Fin 4 → ℝ | (∀ μ : Fin 4, |u μ| ≤ M) ∧ 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2}
  let U : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum) :=
    {p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum | p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum | p.2 ≠ 0} :=
      isOpen_ne.preimage continuous_snd
    have hD_cont : ContinuousOn (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
        gwGradNormSqLoc p.1.2 p.2)
        {p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum | p.2 ≠ 0} := by
      unfold gwGradNormSqLoc gwGradLoc
      refine continuousOn_finsetSum Finset.univ fun j _ => (ContinuousOn.pow ?_ 2)
      refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
      · refine (((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).continuousOn).mul ?_
        exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd).continuousOn.div
          (continuous_norm.comp continuous_snd).continuousOn
          fun p hp => (norm_pos_iff.mpr hp).ne'
      · exact ((continuous_apply j.succ).comp (continuous_snd.comp continuous_fst)).continuousOn
    have h2 : IsOpen ({p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum | p.2 ≠ 0} ∩
        (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
          gwGradNormSqLoc p.1.2 p.2) ⁻¹' Set.Ioi 0) :=
      hD_cont.isOpen_inter_preimage h1 isOpen_Ioi
    exact h2
  have hU_sub : ∀ p ∈ U, p.2 ≠ 0 ∧ 0 < gwGradNormSqLoc p.1.2 p.2 := fun _ hp => hp
  let Kset : Set ((ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum) :=
    (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ S) ×ˢ Metric.closedBall gwCenter 1
  have hKU : Kset ⊆ U := by
    intro p hp
    have hk0 : p.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      (norm_ge_one_of_mem_closedBall_gwCenterLoc hp.2))
    exact ⟨hk0, gwGradNormSqLoc_pos_of_spacelike hp.1.2.2 hk0⟩
  let F₀ : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum → ℂ := fun p =>
    a p.2 * Complex.exp ((∑ μ : Fin 4, x0 p.1.1 μ * gwMomentum4 p.2 μ : ℝ) * Complex.I)
  let F₁ := gwIBPStepParam F₀
  let F₂ := gwIBPStepParam F₁
  let F₃ := gwIBPStepParam F₂
  have hF₀_sm : ContDiffOn ℝ ∞ F₀ U := by
    have hgm : ∀ μ : Fin 4,
        ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => gwMomentum4 p.2 μ) U := by
      intro μ
      fin_cases μ
      · refine contDiffOn_const.mul ?_
        intro p hp
        exact ((contDiffAt_norm ℝ (hU_sub p hp).1).comp p contDiffAt_snd).contDiffWithinAt
      · exact (contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 3) :
          PauliJordan.Momentum →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff).contDiffOn
      · exact (contDiff_const.mul ((EuclideanSpace.proj (1 : Fin 3) :
          PauliJordan.Momentum →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff).contDiffOn
      · exact (contDiff_const.mul ((EuclideanSpace.proj (2 : Fin 3) :
          PauliJordan.Momentum →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff).contDiffOn
    have hx0_sm : ∀ μ : Fin 4,
        ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => x0 p.1.1 μ) U := by
      intro μ
      have heq : (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum => x0 p.1.1 μ) =
          fun p => (Λ.val μ 0 + Λ.val μ 1) * p.1.1 + g.1 μ := by
        ext p
        simp only [x0, lorentzAction, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [heq]
      exact ((contDiff_const.mul ((ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × (Fin 4 → ℝ)) PauliJordan.Momentum)).contDiff).add
        contDiff_const).contDiffOn
    have hph_sm : ContDiffOn ℝ ∞ (fun p : (ℝ × (Fin 4 → ℝ)) × PauliJordan.Momentum =>
        ∑ μ : Fin 4, x0 p.1.1 μ * gwMomentum4 p.2 μ) U :=
      ContDiffOn.sum fun μ _ => (hx0_sm μ).mul (hgm μ)
    exact (ha_smooth.comp contDiff_snd).contDiffOn.mul
      (Complex.contDiff_exp.comp_contDiffOn
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hph_sm).mul contDiffOn_const))
  have hF₀_sp : ∀ θ k, k ∉ Metric.closedBall gwCenter 1 → F₀ (θ, k) = 0 := fun _ k hk => by
    simp [F₀, ha_supp k hk]
  obtain ⟨hF₁_sm, hF₁_sp⟩ := gwIBPStepParam_smooth_and_supp U hU_open hU_sub F₀ hF₀_sm hF₀_sp
  obtain ⟨hF₂_sm, hF₂_sp⟩ := gwIBPStepParam_smooth_and_supp U hU_open hU_sub F₁ hF₁_sm hF₁_sp
  obtain ⟨hF₃_sm, hF₃_sp⟩ := gwIBPStepParam_smooth_and_supp U hU_open hU_sub F₂ hF₂_sm hF₂_sp
  have hS_comp : IsCompact S := by
    have hcube : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hS_sub : S ⊆ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-M) M := fun u hu μ _ =>
      abs_le.mp (hu.1 μ)
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {u : Fin 4 → ℝ | ∀ μ : Fin 4, |u μ| ≤ M} := by
        have heq : {u : Fin 4 → ℝ | ∀ μ : Fin 4, |u μ| ≤ M} =
            ⋂ μ : Fin 4, {u : Fin 4 → ℝ | |u μ| ≤ M} := by ext u; simp
        rw [heq]
        exact isClosed_iInter fun μ => isClosed_le (continuous_apply μ).abs continuous_const
      have h2 : IsClosed {u : Fin 4 → ℝ | 1 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 - u 0 ^ 2} :=
        isClosed_le continuous_const
          (((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
            ((continuous_apply 3).pow 2)).sub ((continuous_apply 0).pow 2))
      exact h1.inter h2
    exact hcube.of_isClosed_subset hS_closed hS_sub
  have hK_comp : IsCompact Kset :=
    (isCompact_Icc.prod hS_comp).prod (isCompact_closedBall gwCenter 1)
  have hu_mem : ∀ y : Fin 2 → ℝ, y ≠ 0 →
      (Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]) ∈ S := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hy0 : |(1 / ‖y‖) * y 0| ≤ 1 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hr), one_div_mul_eq_div, div_le_one hr]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1 : |(1 / ‖y‖) * y 1| ≤ 1 := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hr), one_div_mul_eq_div, div_le_one hr]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 1
    constructor
    · intro μ
      have hmul : (Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]) μ =
          Λ.val μ 2 * ((1 / ‖y‖) * y 0) + Λ.val μ 3 * ((1 / ‖y‖) * y 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hmul]
      have h1 : |Λ.val μ 2| * |(1 / ‖y‖) * y 0| ≤ |Λ.val μ 2| :=
        mul_le_of_le_one_right (abs_nonneg _) hy0
      have h2 : |Λ.val μ 3| * |(1 / ‖y‖) * y 1| ≤ |Λ.val μ 3| :=
        mul_le_of_le_one_right (abs_nonneg _) hy1
      have hsum : |Λ.val μ 2| + |Λ.val μ 3| ≤ ∑ ν : Fin 4, (|Λ.val ν 2| + |Λ.val ν 3|) :=
        Finset.single_le_sum (f := fun ν : Fin 4 => |Λ.val ν 2| + |Λ.val ν 3|)
          (fun ν _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ μ)
      calc |Λ.val μ 2 * ((1 / ‖y‖) * y 0) + Λ.val μ 3 * ((1 / ‖y‖) * y 1)|
          ≤ |Λ.val μ 2 * ((1 / ‖y‖) * y 0)| + |Λ.val μ 3 * ((1 / ‖y‖) * y 1)| := abs_add_le _ _
        _ = |Λ.val μ 2| * |(1 / ‖y‖) * y 0| + |Λ.val μ 3| * |(1 / ‖y‖) * y 1| := by
            rw [abs_mul (Λ.val μ 2), abs_mul (Λ.val μ 3)]
        _ ≤ |Λ.val μ 2| + |Λ.val μ 3| := add_le_add h1 h2
        _ ≤ ∑ ν : Fin 4, (|Λ.val ν 2| + |Λ.val ν 3|) := hsum
        _ ≤ M := by dsimp only [M]; linarith
    · have hpres := MassShellLorentz.preserves_metric_pair Λ
        ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
        ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
      have hexp : ∀ v : Fin 4 → ℝ, dotProduct v (minkowskiMetric *ᵥ v) =
          v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 := fun v => by
        simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        norm_num
        ring
      rw [hexp, hexp] at hpres
      have hnorm_sq : 1 ≤ ((1 / ‖y‖) * y 0) ^ 2 + ((1 / ‖y‖) * y 1) ^ 2 := by
        have hmax : ‖y‖ = |y 0| ∨ ‖y‖ = |y 1| := by
          have hpi : ‖y‖ = max ‖y 0‖ ‖y 1‖ := le_antisymm
            ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i => by
              fin_cases i
              · exact le_max_left _ _
              · exact le_max_right _ _)
            (max_le (norm_le_pi_norm y 0) (norm_le_pi_norm y 1))
          rcases max_choice ‖y 0‖ ‖y 1‖ with h | h
          · left; rw [hpi, h, Real.norm_eq_abs]
          · right; rw [hpi, h, Real.norm_eq_abs]
        rcases hmax with h | h
        · have h0 : ((1 / ‖y‖) * y 0) ^ 2 = 1 := by
            rw [mul_pow, _root_.one_div_pow, one_div_mul_eq_div,
              div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'), h, sq_abs]
          nlinarith [sq_nonneg ((1 / ‖y‖) * y 1)]
        · have h1 : ((1 / ‖y‖) * y 1) ^ 2 = 1 := by
            rw [mul_pow, _root_.one_div_pow, one_div_mul_eq_div,
              div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'), h, sq_abs]
          nlinarith [sq_nonneg ((1 / ‖y‖) * y 0)]
      have hrhs : (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 1 ^ 2 +
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 2 ^ 2 +
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 3 ^ 2 -
          (![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] : Fin 4 → ℝ) 0 ^ 2 =
          ((1 / ‖y‖) * y 0) ^ 2 + ((1 / ‖y‖) * y 1) ^ 2 := by
        simp
      rw [hpres, hrhs]
      exact hnorm_sq
  have hK_ne : Kset.Nonempty := by
    have h10 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0; norm_num at this
    exact ⟨((s₀, _), gwCenter), ⟨⟨by linarith, by linarith⟩, hu_mem ![1, 0] h10⟩,
      Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne
    ((hF₃_sm.continuousOn.mono hKU).norm)
  let B : ℝ := ‖F₃ p₀‖
  have hB_nn : 0 ≤ B := norm_nonneg _
  let C₀ : ℝ := ∫ k : PauliJordan.Momentum, ‖a k‖
  let C₁ : ℝ := B * volume.real (Metric.closedBall gwCenter 1)
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hB_nn ENNReal.toReal_nonneg
  refine ⟨8 * max C₀ C₁, by positivity, fun s hs y => ?_⟩
  have hbound0 : ‖∫ k : PauliJordan.Momentum, a k * Complex.exp ((∑ μ : Fin 4,
      LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ ≤ C₀ := by
    calc ‖∫ k : PauliJordan.Momentum, a k * Complex.exp ((∑ μ : Fin 4,
            LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖
        ≤ ∫ k : PauliJordan.Momentum, ‖a k * Complex.exp ((∑ μ : Fin 4,
            LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = C₀ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hy : ‖y‖ ≤ 1
  · have hden : (1 + ‖y‖) ^ 3 ≤ 8 := by
      calc (1 + ‖y‖) ^ 3 ≤ (1 + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 := by norm_num
    have hden_pos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ‖∫ k : PauliJordan.Momentum, a k * Complex.exp ((∑ μ : Fin 4,
            LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)‖ *
            (1 + ‖y‖) ^ 3
        ≤ C₀ * 8 := mul_le_mul hbound0 hden hden_pos.le hC₀_nn
      _ ≤ 8 * max C₀ C₁ := by linarith [le_max_left C₀ C₁]
  · have hy_gt : 1 < ‖y‖ := lt_of_not_ge hy
    have hr : 0 < ‖y‖ := zero_lt_one.trans hy_gt
    have hy_ne : y ≠ 0 := norm_pos_iff.mp hr
    let u : Fin 4 → ℝ := Λ.val *ᵥ ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1]
    have huS : u ∈ S := hu_mem y hy_ne
    let θ : ℝ × (Fin 4 → ℝ) := (s, u)
    have hθ_mem : ∀ k ∈ Metric.closedBall gwCenter 1, (θ, k) ∈ U := fun k hk =>
      hKU ⟨⟨hs, huS⟩, hk⟩
    have hsplit_phase : ∀ k : PauliJordan.Momentum,
        a k * Complex.exp ((∑ μ : Fin 4,
            LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I) =
          F₀ (θ, k) * Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I) := by
      intro k
      dsimp only [F₀, θ]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have hlin : LinearizedAreaIdentity.poincareEdgeParam g s y = x0 s + ‖y‖ • u := by
        unfold LinearizedAreaIdentity.poincareEdgeParam x0 lorentzAction u
        have hvec : LinearizedAreaIdentity.stdEdgeParam s y =
            ![s, s, 0, 0] + ‖y‖ • ![0, 0, (1 / ‖y‖) * y 0, (1 / ‖y‖) * y 1] := by
          ext μ; fin_cases μ <;> simp [LinearizedAreaIdentity.stdEdgeParam, hr.ne']
        rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul]
        ext μ; simp [Λ]; ring
      rw [hlin]
      have hsum : (∑ μ : Fin 4, (x0 s + ‖y‖ • u) μ * gwMomentum4 k μ) =
          (∑ μ : Fin 4, x0 s μ * gwMomentum4 k μ) + ‖y‖ * gwPhaseLoc u k := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        unfold gwPhaseLoc gwMomentum4
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hsum]
      push_cast
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit_phase)]
    have hstep1 := gwIBPStepParam_integral θ huS.2 ‖y‖ hr U hU_open hθ_mem hU_sub F₀ hF₀_sm hF₀_sp
    have hstep2 := gwIBPStepParam_integral θ huS.2 ‖y‖ hr U hU_open hθ_mem hU_sub F₁ hF₁_sm hF₁_sp
    have hstep3 := gwIBPStepParam_integral θ huS.2 ‖y‖ hr U hU_open hθ_mem hU_sub F₂ hF₂_sm hF₂_sp
    rw [hstep1, hstep2, hstep3]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
    have hF3_bound : ‖∫ k : PauliJordan.Momentum, F₃ (θ, k) *
        Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖ ≤ C₁ := by
      have hset : (∫ k : PauliJordan.Momentum, F₃ (θ, k) *
            Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)) =
          ∫ k in Metric.closedBall gwCenter 1, F₃ (θ, k) *
            Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I) := by
        rw [← MeasureTheory.integral_indicator Metric.isClosed_closedBall.measurableSet]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        by_cases hk : k ∈ Metric.closedBall gwCenter 1
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk, show F₃ (θ, k) = 0 from hF₃_sp θ k hk, zero_mul]
      rw [hset]
      calc ‖∫ k in Metric.closedBall gwCenter 1, F₃ (θ, k) *
              Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖
          ≤ ∫ k in Metric.closedBall gwCenter 1, ‖F₃ (θ, k) *
              Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _k in Metric.closedBall gwCenter 1, B := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_closedBall_lt_top.ne))
              Metric.isClosed_closedBall.measurableSet ?_
            · have hcont : ContinuousOn (fun k => ‖F₃ (θ, k) *
                  Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖)
                  (Metric.closedBall gwCenter 1) := by
                have h1 : ContinuousOn (fun k => F₃ (θ, k)) (Metric.closedBall gwCenter 1) :=
                  hF₃_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                    hθ_mem
                have h2 : Continuous (fun k =>
                    Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)) := by
                  unfold gwPhaseLoc
                  exact Complex.continuous_exp.comp
                    ((Complex.continuous_ofReal.comp
                      (continuous_const.mul (continuous_const.mul
                        ((((continuous_const.mul continuous_norm).add
                          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0))).add
                          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))).add
                          (continuous_const.mul
                            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))))).mul
                      continuous_const)
                exact (h1.mul h2.continuousOn).norm
              exact hcont.integrableOn_compact (isCompact_closedBall gwCenter 1)
            · intro k hk
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hp₀_max ⟨⟨hs, huS⟩, hk⟩
        _ = C₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hden_pos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have hden_le : (1 + ‖y‖) ^ 3 ≤ 8 * ‖y‖ ^ 3 := by
      calc (1 + ‖y‖) ^ 3 ≤ (2 * ‖y‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * ‖y‖ ^ 3 := by ring
    have hr3_pos : 0 < ‖y‖ ^ 3 := pow_pos hr 3
    have hmul : ‖y‖⁻¹ * (‖y‖⁻¹ * (‖y‖⁻¹ * ‖∫ k : PauliJordan.Momentum, F₃ (θ, k) *
        Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖)) ≤ C₁ / ‖y‖ ^ 3 := by
      have h1 : ‖y‖⁻¹ * (‖y‖⁻¹ * (‖y‖⁻¹ * ‖∫ k : PauliJordan.Momentum, F₃ (θ, k) *
          Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖)) =
          ‖∫ k : PauliJordan.Momentum, F₃ (θ, k) *
            Complex.exp ((‖y‖ * gwPhaseLoc u k : ℝ) * Complex.I)‖ / ‖y‖ ^ 3 := by
        rw [div_eq_mul_inv, pow_three, mul_inv, mul_inv]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right hF3_bound hr3_pos.le
    refine hmul.trans ?_
    rw [div_le_div_iff₀ hr3_pos hden_pos]
    calc C₁ * (1 + ‖y‖) ^ 3
        ≤ C₁ * (8 * ‖y‖ ^ 3) := mul_le_mul_of_nonneg_left hden_le hC₁_nn
      _ = (8 * C₁) * ‖y‖ ^ 3 := by ring
      _ ≤ (8 * max C₀ C₁) * ‖y‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right C₀ C₁]) hr3_pos.le

private theorem localizedVacuumGW_entry_s_derivs (g : PoincareCover) (y : Fin 2 → ℝ)
    (α β : Fin 4) (s : ℝ) :
    let kg : Fin 4 → ℝ := LinearizedAreaIdentity.poincareNullDir g
    let a₀ : PauliJordan.Momentum → ℂ := fun k => (gwBump k : ℂ) * (gwPolarization k α β : ℂ)
    let a₁ : PauliJordan.Momentum → ℂ := fun k =>
      ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I * a₀ k
    let a₂ : PauliJordan.Momentum → ℂ := fun k =>
      -((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) ^ 2 * a₀ k
    (LinearizedEinsteinExistence.localizedVacuumGW
        (LinearizedAreaIdentity.poincareEdgeParam g s y) α β =
      (∫ k : PauliJordan.Momentum, a₀ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re) ∧
    HasDerivAt (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
        (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β)
      ((∫ k : PauliJordan.Momentum, a₁ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re) s ∧
    HasDerivAt (deriv fun τ => LinearizedEinsteinExistence.localizedVacuumGW
        (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β)
      ((∫ k : PauliJordan.Momentum, a₂ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re) s := by
  intro kg a₀ a₁ a₂
  have hedge_lin : ∀ τ : ℝ, LinearizedAreaIdentity.poincareEdgeParam g τ y =
      LinearizedAreaIdentity.poincareEdgeParam g 0 y + τ • kg := by
    intro τ
    dsimp only [kg]
    unfold LinearizedAreaIdentity.poincareEdgeParam LinearizedAreaIdentity.poincareNullDir
      LinearizedAreaIdentity.stdEdgeParam LinearizedAreaIdentity.stdNullVec lorentzAction
    have hv : (![τ, τ, y 0, y 1] : Fin 4 → ℝ) = ![0, 0, y 0, y 1] + τ • ![1, 1, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext i; simp; ring
  have hph_lin : ∀ (τ : ℝ) (k : PauliJordan.Momentum),
      (∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ) =
        (∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g 0 y μ * gwMomentum4 k μ) +
          τ * (∑ μ : Fin 4, kg μ * gwMomentum4 k μ) := by
    intro τ k
    rw [hedge_lin τ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ha₀_cont : Continuous a₀ := by
    have hp : Continuous (fun k : PauliJordan.Momentum => gwPolarization k α β) := by
      have hu : ∀ a : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecU k a) := fun a => by
        fin_cases a
        · exact continuous_const
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg
        · exact continuous_const
      have hv : ∀ a : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwVecV k a) := fun a => by
        fin_cases a
        · exact continuous_const
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).mul
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
        · exact (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).pow 2).add
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2)).neg
      exact ((hu α).mul (hv β)).add ((hv α).mul (hu β))
    exact (Complex.continuous_ofReal.comp gwBump.continuous).mul (Complex.continuous_ofReal.comp hp)
  have hgm_cont : ∀ μ : Fin 4, Continuous (fun k : PauliJordan.Momentum => gwMomentum4 k μ) := by
    intro μ
    fin_cases μ
    · exact continuous_const.mul continuous_norm
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hkg_cont : Continuous (fun k : PauliJordan.Momentum => ∑ μ : Fin 4, kg μ * gwMomentum4 k μ) :=
    continuous_finsetSum _ fun μ _ => continuous_const.mul (hgm_cont μ)
  have hexp_cont : ∀ τ : ℝ, Continuous (fun k : PauliJordan.Momentum =>
      Complex.exp ((∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g τ y μ *
        gwMomentum4 k μ : ℝ) * Complex.I)) := fun τ =>
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun μ _ => continuous_const.mul (hgm_cont μ))).mul continuous_const)
  have hsupp_a0 : ∀ k, k ∉ Metric.closedBall gwCenter 1 → a₀ k = 0 := fun k hk => by
    have h0 : gwBump k = 0 := by
      have : k ∉ Metric.ball gwCenter gwBump.rOut := fun hm => hk (Metric.ball_subset_closedBall hm)
      exact gwBump.zero_of_le_dist (by simpa [Metric.mem_ball, gwBump] using this)
    simp [a₀, h0]
  have hcs_a0 : HasCompactSupport a₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall gwCenter 1)
      (fun k hk => by by_contra hnot; exact hk (hsupp_a0 k hnot))
  have ha₁_cont : Continuous a₁ :=
    ((Complex.continuous_ofReal.comp hkg_cont).mul continuous_const).mul ha₀_cont
  have ha₂_cont : Continuous a₂ :=
    (((Complex.continuous_ofReal.comp hkg_cont).pow 2).neg).mul ha₀_cont
  have hcs_a1 : HasCompactSupport a₁ := hcs_a0.mul_left
  have hcs_a2 : HasCompactSupport a₂ := hcs_a0.mul_left
  have hval : ∀ τ : ℝ, LinearizedEinsteinExistence.localizedVacuumGW
      (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β =
      (∫ k : PauliJordan.Momentum, a₀ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re := by
    intro τ
    have hint : Integrable (fun k : PauliJordan.Momentum => a₀ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)) :=
      (ha₀_cont.mul (hexp_cont τ)).integrable_of_hasCompactSupport hcs_a0.mul_right
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    unfold LinearizedEinsteinExistence.localizedVacuumGW
    simp only [Matrix.of_apply, Complex.reCLM_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only [a₀]
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im]
    ring
  have hdiff_step : ∀ (c c' : PauliJordan.Momentum → ℂ)
      (hc_cont : Continuous c) (hc_cs : HasCompactSupport c)
      (hc'_cont : Continuous c') (hc'_cs : HasCompactSupport c')
      (hc'_eq : ∀ k, c' k = ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I * c k)
      (τ₀ : ℝ),
      HasDerivAt (fun τ => (∫ k : PauliJordan.Momentum, c k * Complex.exp ((∑ μ : Fin 4,
          LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re)
        ((∫ k : PauliJordan.Momentum, c' k * Complex.exp ((∑ μ : Fin 4,
          LinearizedAreaIdentity.poincareEdgeParam g τ₀ y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re)
        τ₀ := by
    intro c c' hc_cont hc_cs hc'_cont hc'_cs hc'_eq τ₀
    let F : ℝ → PauliJordan.Momentum → ℂ := fun τ k =>
      c k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)
    let F' : ℝ → PauliJordan.Momentum → ℂ := fun τ k =>
      c' k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)
    have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) volume :=
      Filter.Eventually.of_forall fun τ => (hc_cont.mul (hexp_cont τ)).aestronglyMeasurable
    have hF_int : Integrable (F τ₀) volume :=
      (hc_cont.mul (hexp_cont τ₀)).integrable_of_hasCompactSupport hc_cs.mul_right
    have hF'_meas : AEStronglyMeasurable (F' τ₀) volume :=
      (hc'_cont.mul (hexp_cont τ₀)).aestronglyMeasurable
    have hbound : ∀ᵐ k ∂volume, ∀ τ ∈ Metric.ball τ₀ 1, ‖F' τ k‖ ≤ ‖c' k‖ :=
      Filter.Eventually.of_forall fun k τ _ => by
        dsimp only [F']
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hbound_int : Integrable (fun k => ‖c' k‖) volume :=
      hc'_cont.norm.integrable_of_hasCompactSupport hc'_cs.norm
    have hderiv : ∀ᵐ k ∂volume, ∀ τ ∈ Metric.ball τ₀ 1, HasDerivAt (fun r => F r k) (F' τ k) τ :=
      Filter.Eventually.of_forall fun k τ _ => by
        have hph_d : HasDerivAt (fun r : ℝ =>
            ((∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g r y μ *
              gwMomentum4 k μ : ℝ) : ℂ) * Complex.I)
            (((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I) τ := by
          have hr1 : HasDerivAt (fun r : ℝ =>
              (∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g 0 y μ * gwMomentum4 k μ) +
                r * (∑ μ : Fin 4, kg μ * gwMomentum4 k μ))
              (∑ μ : Fin 4, kg μ * gwMomentum4 k μ) τ := by
            have hd0 := ((hasDerivAt_id τ).mul_const (∑ μ : Fin 4, kg μ * gwMomentum4 k μ)).const_add
              (∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g 0 y μ * gwMomentum4 k μ)
            simpa only [id_eq, one_mul] using hd0
          have hr2 : HasDerivAt (fun r : ℝ =>
              ∑ μ : Fin 4, LinearizedAreaIdentity.poincareEdgeParam g r y μ * gwMomentum4 k μ)
              (∑ μ : Fin 4, kg μ * gwMomentum4 k μ) τ :=
            hr1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => hph_lin r k)
          exact (hr2.ofReal_comp).mul_const Complex.I
        have hd := (hph_d.cexp).const_mul (c k)
        convert hd using 1
        dsimp only [F']
        rw [hc'_eq k]
        ring
    have hC := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ₀ zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hderiv).2
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ₀ hC
  have hd1 : ∀ τ : ℝ, HasDerivAt (fun r => LinearizedEinsteinExistence.localizedVacuumGW
      (LinearizedAreaIdentity.poincareEdgeParam g r y) α β)
      ((∫ k : PauliJordan.Momentum, a₁ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g τ y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re) τ := by
    intro τ
    have h1 := hdiff_step a₀ a₁ ha₀_cont hcs_a0 ha₁_cont hcs_a1 (fun _ => rfl) τ
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)
  have hd2 : HasDerivAt (deriv fun r => LinearizedEinsteinExistence.localizedVacuumGW
      (LinearizedAreaIdentity.poincareEdgeParam g r y) α β)
      ((∫ k : PauliJordan.Momentum, a₂ k * Complex.exp ((∑ μ : Fin 4,
        LinearizedAreaIdentity.poincareEdgeParam g s y μ * gwMomentum4 k μ : ℝ) * Complex.I)).re) s := by
    have h1 := hdiff_step a₁ a₂ ha₁_cont hcs_a1 ha₂_cont hcs_a2 (fun k => by
      dsimp only [a₁, a₂]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc -((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) ^ 2 * a₀ k
          = ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) *
              ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * (Complex.I * Complex.I) * a₀ k := by
            rw [hI]; ring
        _ = ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I *
              (((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I * a₀ k) := by ring) s
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => (hd1 τ).deriv)
  exact ⟨hval s, hd1 s, hd2⟩

private theorem localizedVacuumGW_plane_uniform_bounds (g : PoincareCover) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ, ∀ α β : Fin 4,
      |LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.poincareEdgeParam g s y) α β| ≤ C / (1 + ‖y‖) ^ 3 ∧
      |deriv (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s| ≤ C / (1 + ‖y‖) ^ 3 ∧
      |deriv (deriv fun τ => LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s| ≤ C / (1 + ‖y‖) ^ 3 := by
  let kg : Fin 4 → ℝ := LinearizedAreaIdentity.poincareNullDir g
  have hsingle : ∀ α β : Fin 4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
        |LinearizedEinsteinExistence.localizedVacuumGW
            (LinearizedAreaIdentity.poincareEdgeParam g s y) α β| ≤ C / (1 + ‖y‖) ^ 3 ∧
        |deriv (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
            (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s| ≤ C / (1 + ‖y‖) ^ 3 ∧
        |deriv (deriv fun τ => LinearizedEinsteinExistence.localizedVacuumGW
            (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro α β
    let a₀ : PauliJordan.Momentum → ℂ := fun k => (gwBump k : ℂ) * (gwPolarization k α β : ℂ)
    let a₁ : PauliJordan.Momentum → ℂ := fun k =>
      ((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) * Complex.I * a₀ k
    let a₂ : PauliJordan.Momentum → ℂ := fun k =>
      -((∑ μ : Fin 4, kg μ * gwMomentum4 k μ : ℝ) : ℂ) ^ 2 * a₀ k
    have ha₀_supp : ∀ k, k ∉ Metric.closedBall gwCenter 1 → a₀ k = 0 := fun k hk => by
      have h0 : gwBump k = 0 :=
        gwBump.zero_of_le_dist (by
          have : k ∉ Metric.ball gwCenter gwBump.rOut := fun hm => hk (Metric.ball_subset_closedBall hm)
          simpa [Metric.mem_ball, gwBump] using this)
      simp [a₀, h0]
    have ha₀_sm : ContDiff ℝ ∞ a₀ := by
      have hu : ∀ a : Fin 4, ContDiff ℝ ∞ (fun k : PauliJordan.Momentum => gwVecU k a) := fun a => by
        fin_cases a
        · exact contDiff_const
        · exact (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.neg
        · exact contDiff_const
      have hv : ∀ a : Fin 4, ContDiff ℝ ∞ (fun k : PauliJordan.Momentum => gwVecV k a) := fun a => by
        fin_cases a
        · exact contDiff_const
        · exact (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.mul
            (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.mul
            (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff
        · exact (((EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.pow 2).add
            ((EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.pow 2)).neg
      have hp : ContDiff ℝ ∞ (fun k : PauliJordan.Momentum => gwPolarization k α β) :=
        ((hu α).mul (hv β)).add ((hv α).mul (hu β))
      exact (Complex.ofRealCLM.contDiff.comp gwBump.contDiff).mul
        (Complex.ofRealCLM.contDiff.comp hp)
    have hkg_smAt : ∀ k ∈ Metric.closedBall gwCenter 1,
        ContDiffAt ℝ ∞ (fun q : PauliJordan.Momentum => ∑ μ : Fin 4, kg μ * gwMomentum4 q μ) k := by
      intro k hk
      have hk0 : k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
        (norm_ge_one_of_mem_closedBall_gwCenterLoc hk))
      refine ContDiffAt.sum fun μ _ => contDiffAt_const.mul ?_
      fin_cases μ
      · exact contDiffAt_const.mul (contDiffAt_norm ℝ hk0)
      · exact contDiffAt_const.mul
          (EuclideanSpace.proj (0 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.contDiffAt
      · exact contDiffAt_const.mul
          (EuclideanSpace.proj (1 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.contDiffAt
      · exact contDiffAt_const.mul
          (EuclideanSpace.proj (2 : Fin 3) : PauliJordan.Momentum →L[ℝ] ℝ).contDiff.contDiffAt
    have ha₁_sm : ContDiff ℝ ∞ a₁ := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp k (hkg_smAt k hk)).mul
          contDiffAt_const).mul ha₀_sm.contDiffAt)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        simp [a₁, ha₀_supp q hq]
    have ha₂_sm : ContDiff ℝ ∞ a₂ := by
      rw [contDiff_iff_contDiffAt]
      intro k
      by_cases hk : k ∈ Metric.closedBall gwCenter 1
      · exact ((((Complex.ofRealCLM.contDiff.contDiffAt.comp k (hkg_smAt k hk)).pow 2).neg).mul
          ha₀_sm.contDiffAt)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hk] with q hq
        simp [a₂, ha₀_supp q hq]
    obtain ⟨C₀, hC₀, h0⟩ := gw_oscInt_plane_decay_uniform_s g s₀ a₀ ha₀_sm ha₀_supp
    obtain ⟨C₁, hC₁, h1⟩ := gw_oscInt_plane_decay_uniform_s g s₀ a₁ ha₁_sm
      (fun k hk => by simp [a₁, ha₀_supp k hk])
    obtain ⟨C₂, hC₂, h2⟩ := gw_oscInt_plane_decay_uniform_s g s₀ a₂ ha₂_sm
      (fun k hk => by simp [a₂, ha₀_supp k hk])
    refine ⟨max C₀ (max C₁ C₂), le_trans hC₀ (le_max_left _ _), fun s hs y => ?_⟩
    obtain ⟨hv, hd1, hd2⟩ := localizedVacuumGW_entry_s_derivs g y α β s
    have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hv]
      exact (Complex.abs_re_le_norm _).trans ((h0 s hs y).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hpos.le))
    · rw [hd1.deriv]
      exact (Complex.abs_re_le_norm _).trans ((h1 s hs y).trans
        (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hpos.le))
    · rw [hd2.deriv]
      exact (Complex.abs_re_le_norm _).trans ((h2 s hs y).trans
        (div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hpos.le))
  choose C hC0 hC using hsingle
  refine ⟨∑ α : Fin 4, ∑ β : Fin 4, C α β,
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hC0 α β,
    fun s hs y α β => ?_⟩
  have hle : C α β ≤ ∑ a : Fin 4, ∑ b : Fin 4, C a b := by
    have h1 : C α β ≤ ∑ b : Fin 4, C α b :=
      Finset.single_le_sum (fun b _ => hC0 α b) (Finset.mem_univ β)
    have h2 : ∑ b : Fin 4, C α b ≤ ∑ a : Fin 4, ∑ b : Fin 4, C a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hC0 a b) (Finset.mem_univ α)
    linarith
  have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
  have h := hC α β s hs y
  exact ⟨h.1.trans (div_le_div_of_nonneg_right hle hpos.le),
    h.2.1.trans (div_le_div_of_nonneg_right hle hpos.le),
    h.2.2.trans (div_le_div_of_nonneg_right hle hpos.le)⟩

end PrivateVacuumGWHelpers

section PrivateGaugeSmoothnessAndAlgebra

private def cutoff1 (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private def invSqrtSafe (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1) / Real.sqrt s

private def sqrt1Sq (w : ℝ) : ℝ := Real.sqrt (1 + w ^ 2)

private def asinhFn (w : ℝ) : ℝ := Real.log (w + Real.sqrt (1 + w ^ 2))

private theorem smoothUnitMassGauge_eq_safe (u x : Fin 4 → ℝ) (a : Fin 4) :
    smoothUnitMassGauge u x a =
      let s := lorentzInner x x
      let isq := invSqrtSafe s
      let w := lorentzInner x u * isq
      cutoff1 s * ((-(2 * sqrt1Sq w * isq)) * (minkowskiMat (d := 4) a a * x a) -
        2 * asinhFn w * (minkowskiMat (d := 4) a a * u a)) := by
  unfold smoothUnitMassGauge rawUnitMassGauge cutoff1 invSqrtSafe sqrt1Sq asinhFn
  set s := lorentzInner x x
  by_cases hs : s ≤ 1
  · have h0 : Real.smoothTransition (s - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h0]
  · push Not at hs
    have h1 : Real.smoothTransition (2 * s - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [h1, one_div]
    have hw : lorentzInner x u / Real.sqrt s = lorentzInner x u * (Real.sqrt s)⁻¹ := div_eq_mul_inv _ _
    rw [hw]
    ring

private theorem smoothTransition_hasTemperateGrowth :
    Function.HasTemperateGrowth Real.smoothTransition := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcs : HasCompactSupport (fderiv ℝ Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro t ht
    by_contra hnot
    apply ht
    have hlt_or : t < 0 ∨ 1 < t := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hnot
    rcases hlt_or with hlt | hgt
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hr)
      rw [hev.fderiv_eq, fderiv_const_apply]
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        exact Real.smoothTransition.one_of_one_le (le_of_lt hr)
      rw [hev.fderiv_eq, fderiv_const_apply]
  have hfd_tg : Function.HasTemperateGrowth (fderiv ℝ Real.smoothTransition) :=
    hcs.hasTemperateGrowth (hsm.fderiv_right (by simp))
  refine hfd_tg.of_fderiv (hsm.differentiable (by simp)) (k := 0) (C := 1) fun t => ?_
  rw [pow_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
  exact Real.smoothTransition.le_one t

private theorem cutoff1_hasTemperateGrowth : Function.HasTemperateGrowth cutoff1 := by
  have hlin : Function.HasTemperateGrowth (fun s : ℝ => s - 1) :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.sub (.const 1)
  exact smoothTransition_hasTemperateGrowth.comp hlin

private theorem sqrt1Sq_hasTemperateGrowth : Function.HasTemperateGrowth sqrt1Sq := by
  have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ ((1 : ℝ) / 2)
  have heq : sqrt1Sq = fun w : ℝ => (1 + ‖w‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    funext w
    simp [sqrt1Sq, Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]
  rwa [heq]

private theorem add_sqrt_one_add_sq_pos (w : ℝ) : 0 < w + Real.sqrt (1 + w ^ 2) := by
  have hsq : |w| < Real.sqrt (1 + w ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
  have hneg : -w ≤ |w| := neg_le_abs w
  linarith

private theorem hasDerivAt_asinhFn (w : ℝ) :
    HasDerivAt asinhFn ((1 + w ^ 2) ^ (-(1 : ℝ) / 2)) w := by
  have hpos1 : 0 < 1 + w ^ 2 := by positivity
  have hpos2 : 0 < w + Real.sqrt (1 + w ^ 2) := add_sqrt_one_add_sq_pos w
  have hr : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2)) (w / Real.sqrt (1 + w ^ 2)) w := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * w) w := by
      simpa using ((hasDerivAt_pow 2 w).const_add 1)
    have h2 := h1.sqrt hpos1.ne'
    convert h2 using 1
    field_simp [(Real.sqrt_pos.mpr hpos1).ne']
  have hsum : HasDerivAt (fun t : ℝ => t + Real.sqrt (1 + t ^ 2))
      (1 + w / Real.sqrt (1 + w ^ 2)) w := (hasDerivAt_id w).add hr
  have hlog := hsum.log hpos2.ne'
  refine hlog.congr_deriv ?_
  have hrt : Real.sqrt (1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  have hrpow : (1 + w ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + w ^ 2))⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos1.le,
      ← Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp [hrt, hpos2.ne']
  ring

private theorem asinhFn_hasTemperateGrowth : Function.HasTemperateGrowth asinhFn := by
  have hderiv_eq : deriv asinhFn = fun w : ℝ => (1 + w ^ 2) ^ (-(1 : ℝ) / 2) :=
    funext fun w => (hasDerivAt_asinhFn w).deriv
  have hderiv_tg : Function.HasTemperateGrowth (deriv asinhFn) := by
    have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 : ℝ) / 2)
    have heq : deriv asinhFn = fun w : ℝ => (1 + ‖w‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
      funext w
      rw [hderiv_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rwa [heq]
  have hfderiv_tg : Function.HasTemperateGrowth (fderiv ℝ asinhFn) := by
    have h1 : fderiv ℝ asinhFn = fun w => deriv asinhFn w • ContinuousLinearMap.id ℝ ℝ := by
      funext w; ext v
      have hd := (hasDerivAt_asinhFn w)
      rw [hd.hasFDerivAt.fderiv, hd.deriv]
      simp [ContinuousLinearMap.smulRight_apply]
    rw [h1]
    exact hderiv_tg.smul (Function.HasTemperateGrowth.const (ContinuousLinearMap.id ℝ ℝ))
  have hdiff : Differentiable ℝ asinhFn := fun w => (hasDerivAt_asinhFn w).differentiableAt
  refine hfderiv_tg.of_fderiv hdiff (k := 1) (C := 1) fun w => ?_
  rw [pow_one, one_mul, Real.norm_eq_abs]
  have h0 : asinhFn 0 = 0 := by simp [asinhFn]
  have hlip : ∀ t : ℝ, ‖deriv asinhFn t‖ ≤ 1 := fun t => by
    rw [hderiv_eq, Real.norm_eq_abs]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hrt : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hrpow : (1 + t ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + t ^ 2))⁻¹ := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow]
    change |(1 + t ^ 2) ^ (-(1 : ℝ) / 2)| ≤ 1
    rw [hrpow, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hrt
  have hbd : |asinhFn w| ≤ |w| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hdiff t) (fun t _ => hlip t)
      convex_univ (mem_univ 0) (mem_univ w)
    simpa [h0, Real.norm_eq_abs] using h
  have hw_abs : ‖w‖ = |w| := Real.norm_eq_abs w
  linarith

private theorem iteratedDeriv_rpow_of_pos (n : ℕ) (r : ℝ) :
    ∀ {s : ℝ}, 0 < s →
      iteratedDeriv n (fun t : ℝ => t ^ r) s =
        (∏ i ∈ Finset.range n, (r - (i : ℝ))) * s ^ (r - (n : ℝ)) := by
  induction n generalizing r with
  | zero =>
    intro s _
    simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ']
    have hev : deriv (fun t : ℝ => t ^ r) =ᶠ[𝓝 s] fun t => r * t ^ (r - 1) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).deriv
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
    rw [ih (r - 1) hs]
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    have hexp : r - 1 - (n : ℝ) = r - ((n : ℝ) + 1) := by ring
    rw [hexp]
    have hprod : (∏ x ∈ Finset.range n, (r - 1 - (x : ℝ))) =
        ∏ x ∈ Finset.range n, (r - ((x : ℝ) + 1)) :=
      Finset.prod_congr rfl fun x _ => by ring
    rw [hprod]
    ring

private theorem invSqrtSafe_hasTemperateGrowth : Function.HasTemperateGrowth invSqrtSafe := by
  have hsm : ContDiff ℝ ∞ invSqrtSafe := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s < 1 / 2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with t ht
      have ht' : t < 1 / 2 := ht
      unfold invSqrtSafe
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
    · push Not at hs
      have hpos : 0 < s := by linarith
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 * t - 1)) s :=
        Real.smoothTransition.contDiff.contDiffAt.comp s
          ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
      have h2 : ContDiffAt ℝ ∞ Real.sqrt s :=
        (contDiffAt_id.sqrt hpos.ne')
      exact h1.div h2 (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨hsm, fun n => ?_⟩
  have hcont : Continuous (fun s => ‖iteratedFDeriv ℝ n invSqrtSafe s‖) :=
    (hsm.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2) |>.exists_isMaxOn
    ⟨1, by norm_num, by norm_num⟩ hcont.continuousOn
  let Ccomp : ℝ := ‖iteratedFDeriv ℝ n invSqrtSafe s₀‖
  let Ctail : ℝ := |∏ i ∈ Finset.range n, (-(1 : ℝ) / 2 - (i : ℝ))|
  refine ⟨0, max Ccomp Ctail, fun s => ?_⟩
  rw [pow_zero, mul_one]
  by_cases h1 : s < 1 / 2
  · have hev : invSqrtSafe =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      have ht' : t < 1 / 2 := ht
      unfold invSqrtSafe
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq]
    cases n with
    | zero =>
      simp only [iteratedDeriv_zero, norm_zero]
      exact le_trans (norm_nonneg _) (le_max_left _ _)
    | succ k =>
      rw [iteratedDeriv_const]
      simp only [ite_self, norm_zero]
      exact le_trans (norm_nonneg _) (le_max_left _ _)
  · push Not at h1
    by_cases h2 : s ≤ 2
    · exact (hs₀ ⟨h1, h2⟩).trans (le_max_left _ _)
    · push Not at h2
      have hev : invSqrtSafe =ᶠ[𝓝 s] fun t : ℝ => t ^ (-(1 : ℝ) / 2) := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        have ht' : 2 < t := ht
        unfold invSqrtSafe
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_div,
          show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by linarith : (0 : ℝ) ≤ t),
          ← Real.sqrt_eq_rpow]
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hev.iteratedDeriv_eq,
        iteratedDeriv_rpow_of_pos n (-(1 : ℝ) / 2) (by linarith : 0 < s),
        Real.norm_eq_abs, abs_mul]
      have hpow_le : |s ^ (-(1 : ℝ) / 2 - (n : ℝ))| ≤ 1 := by
        have hpos : 0 < s ^ (-(1 : ℝ) / 2 - (n : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
        rw [abs_of_pos hpos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc Ctail * |s ^ (-(1 : ℝ) / 2 - (n : ℝ))|
          ≤ Ctail * 1 := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        _ = Ctail := mul_one Ctail
        _ ≤ max Ccomp Ctail := le_max_right _ _

private theorem lorentzInner_pair_hasTemperateGrowth :
    Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lorentzInner p.2 p.1) ∧
    Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lorentzInner p.2 p.2) := by
  have h1 : ∀ μ : Fin 4, Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 μ) := fun μ =>
    ((ContinuousLinearMap.proj (R := ℝ) μ).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  have h2 : ∀ μ : Fin 4, Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 μ) := fun μ =>
    ((ContinuousLinearMap.proj (R := ℝ) μ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  have hexp : ∀ u v : Fin 4 → ℝ,
      lorentzInner u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := fun u v => by
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  constructor
  · have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lorentzInner p.2 p.1) =
        fun p => -(p.2 0) * p.1 0 + p.2 1 * p.1 1 + p.2 2 * p.1 2 + p.2 3 * p.1 3 :=
      funext fun p => hexp p.2 p.1
    rw [heq]
    exact ((((h2 0).neg.mul (h1 0)).add ((h2 1).mul (h1 1))).add
      ((h2 2).mul (h1 2))).add ((h2 3).mul (h1 3))
  · have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => lorentzInner p.2 p.2) =
        fun p => -(p.2 0) * p.2 0 + p.2 1 * p.2 1 + p.2 2 * p.2 2 + p.2 3 * p.2 3 :=
      funext fun p => hexp p.2 p.2
    rw [heq]
    exact ((((h2 0).neg.mul (h2 0)).add ((h2 1).mul (h2 1))).add
      ((h2 2).mul (h2 2))).add ((h2 3).mul (h2 3))

private theorem smoothUnitMassGauge_pair_hasTemperateGrowth (a : Fin 4) :
    Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothUnitMassGauge p.1 p.2 a) := by
  have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothUnitMassGauge p.1 p.2 a) =
      fun p =>
        cutoff1 (lorentzInner p.2 p.2) *
          ((-(2 * sqrt1Sq (lorentzInner p.2 p.1 * invSqrtSafe (lorentzInner p.2 p.2)) *
              invSqrtSafe (lorentzInner p.2 p.2))) * (minkowskiMat (d := 4) a a * p.2 a) -
            2 * asinhFn (lorentzInner p.2 p.1 * invSqrtSafe (lorentzInner p.2 p.2)) *
              (minkowskiMat (d := 4) a a * p.1 a)) :=
    funext fun p => smoothUnitMassGauge_eq_safe p.1 p.2 a
  rw [heq]
  have hs := lorentzInner_pair_hasTemperateGrowth.2
  have hτ := lorentzInner_pair_hasTemperateGrowth.1
  have hisq : Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => invSqrtSafe (lorentzInner p.2 p.2)) :=
    invSqrtSafe_hasTemperateGrowth.comp hs
  have hw : Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
        lorentzInner p.2 p.1 * invSqrtSafe (lorentzInner p.2 p.2)) :=
    hτ.mul hisq
  have hxa : Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 a) :=
    ((ContinuousLinearMap.proj (R := ℝ) a).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  have hua : Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 a) :=
    ((ContinuousLinearMap.proj (R := ℝ) a).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  exact (cutoff1_hasTemperateGrowth.comp hs).mul
    (((((Function.HasTemperateGrowth.const (2 : ℝ)).mul
        (sqrt1Sq_hasTemperateGrowth.comp hw)).mul hisq).neg.mul
        ((Function.HasTemperateGrowth.const (minkowskiMat (d := 4) a a)).mul hxa)).sub
      (((Function.HasTemperateGrowth.const (2 : ℝ)).mul
        (asinhFn_hasTemperateGrowth.comp hw)).mul
        ((Function.HasTemperateGrowth.const (minkowskiMat (d := 4) a a)).mul hua)))

private theorem contDiff_pair_inr (u : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => (u, z)) := by
  let inr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
  have heq : (fun z : Fin 4 → ℝ => (u, z)) = fun z => (u, (0 : Fin 4 → ℝ)) + inr z := by
    funext z; ext <;> simp [inr]
  rw [heq]
  exact contDiff_const.add inr.contDiff

private theorem hasFDerivAt_pair_inr (u x : Fin 4 → ℝ) :
    HasFDerivAt (fun z : Fin 4 → ℝ => (u, z))
      ((0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) x := by
  let inr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
  have heq : (fun z : Fin 4 → ℝ => (u, z)) = fun z => (u, (0 : Fin 4 → ℝ)) + inr z := by
    funext z; ext <;> simp [inr]
  rw [heq]
  have h := (hasFDerivAt_const (u, (0 : Fin 4 → ℝ)) x).add (inr.hasFDerivAt (x := x))
  rw [zero_add] at h
  exact h

private theorem contDiff_slice_of_temperate {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
    (hK : Function.HasTemperateGrowth K) (u : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun z => K (u, z)) :=
  hK.1.comp (contDiff_pair_inr u)

private theorem differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun z => f z / g z) x := by
  have heq : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
  rw [heq]
  exact hf.fun_mul (hg.fun_inv hx)

private theorem pd_eq_deriv_line {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (a : Fin 4) :
    pd a φ x = deriv (fun t : ℝ => φ (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
      (Pi.single a (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin 4 → ℝ)).const_add x
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) := by
    simpa using hφ.hasFDerivAt
  exact (h1.comp_hasDerivAt 0 hline).deriv.symm

private theorem hasDerivAt_lorentzInner_self_line (x : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
        (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)))
      (2 * (minkowskiMat (d := 4) a a * x a)) 0 := by
  have hfun : (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
      (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))) =
      fun t => lorentzInner x x + (2 * (minkowskiMat (d := 4) a a * x a)) * t +
        minkowskiMat (d := 4) a a * t ^ 2 := by
    funext t
    fin_cases a <;>
      simp [lorentzInner, minkowskiMetric, minkowskiMat, minkowskiDiag, dotProduct, Matrix.mulVec,
        Fin.sum_univ_four, Pi.single_apply] <;> ring
  rw [hfun]
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (minkowskiMat (d := 4) a a * x a))).const_add
    (lorentzInner x x)
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (minkowskiMat (d := 4) a a)
  have h3 := h1.add h2
  refine h3.congr_deriv ?_
  simp

private theorem hasDerivAt_lorentzInner_right_line (u x : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) u)
      (minkowskiMat (d := 4) a a * u a) 0 := by
  have hfun : (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) u) =
      fun t => lorentzInner x u + (minkowskiMat (d := 4) a a * u a) * t := by
    funext t
    fin_cases a <;>
      simp [lorentzInner, minkowskiMetric, minkowskiMat, minkowskiDiag, dotProduct, Matrix.mulVec,
        Fin.sum_univ_four, Pi.single_apply] <;> ring
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (minkowskiMat (d := 4) a a * u a)).const_add
    (lorentzInner x u)

private theorem lorentzInner_self_contDiff :
    ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => lorentzInner z z) := by
  have heq : (fun z : Fin 4 → ℝ => lorentzInner z z) =
      fun z => -(z 0) * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 := by
    funext z
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  rw [heq]
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff
  exact ((((hp 0).neg.mul (hp 0)).add ((hp 1).mul (hp 1))).add
    ((hp 2).mul (hp 2))).add ((hp 3).mul (hp 3))

private theorem lorentzInner_right_contDiff (u : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => lorentzInner z u) := by
  have heq : (fun z : Fin 4 → ℝ => lorentzInner z u) =
      fun z => -(z 0) * u 0 + z 1 * u 1 + z 2 * u 2 + z 3 * u 3 := by
    funext z
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  rw [heq]
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff
  exact ((((hp 0).neg.mul contDiff_const).add ((hp 1).mul contDiff_const)).add
    ((hp 2).mul contDiff_const)).add ((hp 3).mul contDiff_const)

private theorem isOpen_lorentzInner_gt (c : ℝ) :
    IsOpen {z : Fin 4 → ℝ | c < lorentzInner z z} :=
  isOpen_lt continuous_const lorentzInner_self_contDiff.continuous

private theorem hasTemperateGrowth_fderiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Function.HasTemperateGrowth g) (v : E) :
    Function.HasTemperateGrowth (fun x => fderiv ℝ g x v) := by
  have hsm : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) :=
    (hg.1.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨hsm, fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hg.2 (n + 1)
  refine ⟨k, max C 0 * ‖v‖, fun x => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ g y v) x‖ ≤
      ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ * ‖v‖ := by
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
    have hcomp : (fun y => fderiv ℝ g y v) = ev ∘ (fderiv ℝ g) := rfl
    have hfd_sm : ContDiff ℝ ∞ (fderiv ℝ g) := hg.1.fderiv_right (by simp)
    rw [hcomp, ev.iteratedFDeriv_comp_left hfd_sm.contDiffAt (by simp)]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ g) x)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ :=
          ev.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
            fun L => (L.le_opNorm v).trans_eq (mul_comm _ _)) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ n (fderiv ℝ g) x‖ * ‖v‖ := mul_comm _ _
  rw [norm_iteratedFDeriv_fderiv] at h1
  calc ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ g y v) x‖
      ≤ ‖iteratedFDeriv ℝ (n + 1) g x‖ * ‖v‖ := h1
    _ ≤ (C * (1 + ‖x‖) ^ k) * ‖v‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)
    _ ≤ (max C 0 * (1 + ‖x‖) ^ k) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
          (norm_nonneg v)
    _ = max C 0 * ‖v‖ * (1 + ‖x‖) ^ k := by ring

private theorem smoothDipoleGauge_pair_hasTemperateGrowth (c a : Fin 4) :
    Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothDipoleGauge p.1 c p.2 a) := by
  let G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ := fun p => smoothUnitMassGauge p.1 p.2 a
  have hG : Function.HasTemperateGrowth G := smoothUnitMassGauge_pair_hasTemperateGrowth a
  have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothDipoleGauge p.1 c p.2 a) =
      fun p => fderiv ℝ G p (0, Pi.single c (1 : ℝ)) := by
    funext p
    have hdiffG : DifferentiableAt ℝ G p := hG.1.differentiable (by simp) p
    have hcomp := hdiffG.hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    change HasFDerivAt (fun z : Fin 4 → ℝ => smoothUnitMassGauge p.1 z a) _ p.2 at hcomp
    unfold smoothDipoleGauge pd
    rw [hcomp.fderiv]
    rfl
  rw [heq]
  exact hasTemperateGrowth_fderiv_apply hG (0, Pi.single c (1 : ℝ))

private theorem hasTemperateGrowth_slice_bound
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hK : Function.HasTemperateGrowth K) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (u x : Fin 4 → ℝ),
      ‖iteratedFDeriv ℝ n (fun z => K (u, z)) x‖ ≤ C * (1 + ‖u‖ + ‖x‖) ^ k := by
  obtain ⟨k, C, hC⟩ := hK.2 n
  refine ⟨k, max C 0, le_max_right _ _, fun u x => ?_⟩
  let incl : (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun z => (u, z)
  have hcomp : (fun z => K (u, z)) = K ∘ incl := rfl
  let inr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
  have hincl : incl = fun z => (u, (0 : Fin 4 → ℝ)) + inr z := by
    funext z; ext <;> simp [incl, inr]
  have hnorm_inr : ‖inr‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simp [inr, Prod.norm_def]
  have hifd : iteratedFDeriv ℝ n (fun z => K (u, z)) x =
      (iteratedFDeriv ℝ n K (u, x)).compContinuousLinearMap (fun _ => inr) := by
    rw [hcomp, hincl]
    have hshift : (K ∘ fun z => (u, (0 : Fin 4 → ℝ)) + inr z) =
        (fun w => K ((u, (0 : Fin 4 → ℝ)) + w)) ∘ inr := rfl
    have hKs : ContDiff ℝ n (fun w => K ((u, (0 : Fin 4 → ℝ)) + w)) :=
      (hK.1.comp (contDiff_const.add contDiff_id)).of_le (by simp)
    rw [hshift, inr.iteratedFDeriv_comp_right hKs x le_rfl]
    have htr : iteratedFDeriv ℝ n (fun w => K ((u, (0 : Fin 4 → ℝ)) + w)) (inr x) =
        iteratedFDeriv ℝ n K ((u, (0 : Fin 4 → ℝ)) + inr x) :=
      iteratedFDeriv_comp_add_left n (u, (0 : Fin 4 → ℝ)) (inr x) (f := K)
    rw [htr]
    have hpt : (u, (0 : Fin 4 → ℝ)) + inr x = (u, x) := by ext <;> simp [inr]
    rw [hpt]
  rw [hifd]
  have hcomp_le : ‖(iteratedFDeriv ℝ n K (u, x)).compContinuousLinearMap (fun _ => inr)‖ ≤
      ‖iteratedFDeriv ℝ n K (u, x)‖ * ∏ _i : Fin n, ‖inr‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod_le : (∏ _i : Fin n, ‖inr‖) ≤ 1 := by
    calc (∏ _i : Fin n, ‖inr‖) = ‖inr‖ ^ n := by simp
      _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm_inr n
      _ = 1 := one_pow n
  have hux : 1 + ‖(u, x)‖ ≤ 1 + ‖u‖ + ‖x‖ := by
    rw [Prod.norm_def]
    linarith [max_le_add_of_nonneg (norm_nonneg u) (norm_nonneg x)]
  calc ‖(iteratedFDeriv ℝ n K (u, x)).compContinuousLinearMap (fun _ => inr)‖
      ≤ ‖iteratedFDeriv ℝ n K (u, x)‖ * 1 :=
        hcomp_le.trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
    _ = ‖iteratedFDeriv ℝ n K (u, x)‖ := mul_one _
    _ ≤ C * (1 + ‖(u, x)‖) ^ k := hC (u, x)
    _ ≤ max C 0 * (1 + ‖u‖ + ‖x‖) ^ k :=
        mul_le_mul (le_max_left C 0) (pow_le_pow_left₀ (by positivity) hux k)
          (by positivity) (le_max_right C 0)

private theorem modeVelocity4_norm_le (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) :
    ‖modeVelocity4 m hm p‖ ≤ (1 + 1 / m) * (1 + ‖p‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => ?_
  rw [Real.norm_eq_abs]
  fin_cases μ
  · change |onShellEnergy m hm p / m| ≤ _
    rw [abs_of_pos (div_pos (onShellEnergy_pos m hm p) hm)]
    have hω : onShellEnergy m hm p ≤ m + ‖p‖ := by
      unfold onShellEnergy
      have hsq : ‖p‖ ^ 2 + m ^ 2 ≤ (m + ‖p‖) ^ 2 := by nlinarith [norm_nonneg p]
      calc Real.sqrt (‖p‖ ^ 2 + m ^ 2) ≤ Real.sqrt ((m + ‖p‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = m + ‖p‖ := Real.sqrt_sq (by positivity)
    calc onShellEnergy m hm p / m ≤ (m + ‖p‖) / m := div_le_div_of_nonneg_right hω hm.le
      _ = 1 + (1 / m) * ‖p‖ := by field_simp [hm.ne']
      _ ≤ (1 + 1 / m) * (1 + ‖p‖) := by nlinarith [norm_nonneg p, one_div_pos.mpr hm]
  · change |-(p 0) / m| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hm]
    have hp0 : |p 0| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
    calc |p 0| / m ≤ ‖p‖ / m := div_le_div_of_nonneg_right hp0 hm.le
      _ = (1 / m) * ‖p‖ := by ring
      _ ≤ (1 + 1 / m) * (1 + ‖p‖) := by nlinarith [norm_nonneg p, one_div_pos.mpr hm]
  · change |-(p 1) / m| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hm]
    have hp1 : |p 1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 1
    calc |p 1| / m ≤ ‖p‖ / m := div_le_div_of_nonneg_right hp1 hm.le
      _ = (1 / m) * ‖p‖ := by ring
      _ ≤ (1 + 1 / m) * (1 + ‖p‖) := by nlinarith [norm_nonneg p, one_div_pos.mpr hm]
  · change |-(p 2) / m| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hm]
    have hp2 : |p 2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 2
    calc |p 2| / m ≤ ‖p‖ / m := div_le_div_of_nonneg_right hp2 hm.le
      _ = (1 / m) * ‖p‖ := by ring
      _ ≤ (1 + 1 / m) * (1 + ‖p‖) := by nlinarith [norm_nonneg p, one_div_pos.mpr hm]

private theorem weights_schwartz_decay (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C ∧
      ∀ j : Fin 3, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := by
  let g := massShellRestrictionSchwartz m hm f
  have hfg : massShellRestrictionFn m hm f = ⇑g :=
    funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
  have hpoly : ∀ n : ℕ, ∃ Cn : ℝ, 0 ≤ Cn ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * ‖iteratedFDeriv ℝ n g p‖ ≤ Cn := by
    intro n
    have hpow : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ p : PauliJordan.Momentum,
        ‖p‖ ^ j * ‖iteratedFDeriv ℝ n g p‖ ≤ Cj := fun j => by
      obtain ⟨Cj, hCj⟩ := g.decay' j n
      exact ⟨max Cj 0, le_max_right _ _, fun p => (hCj p).trans (le_max_left _ _)⟩
    choose Cj hCj0 hCj using hpow
    refine ⟨∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * Cj j,
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hCj0 j), fun p => ?_⟩
    calc (1 + ‖p‖) ^ M * ‖iteratedFDeriv ℝ n g p‖
        = (∑ j ∈ Finset.range (M + 1), ‖p‖ ^ j * (Nat.choose M j : ℝ)) *
            ‖iteratedFDeriv ℝ n g p‖ := by
          rw [add_comm 1 ‖p‖, add_pow]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by simp
      _ = ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) *
            (‖p‖ ^ j * ‖iteratedFDeriv ℝ n g p‖) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * Cj j :=
          Finset.sum_le_sum fun j _ => by gcongr; exact hCj j p
  obtain ⟨C0M, hC0M, hb0M⟩ := hpoly 0
  obtain ⟨C1M, hC1M, hb1M⟩ := hpoly 1
  obtain ⟨C00, hC00⟩ := g.decay' 0 0
  let C0 : ℝ := max C00 0
  have hC0_nn : 0 ≤ C0 := le_max_right _ _
  have hg0_le : ∀ p : PauliJordan.Momentum, ‖g p‖ ≤ C0 := fun p => by
    have h := hC00 p
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  let K : ℝ := (2 * Real.pi * |G| * m * C0) * C0M + (|G| * m * C0) * C1M
  refine ⟨K, by positivity, fun p => ⟨?_, fun j => ?_⟩⟩
  · unfold monopoleWeight
    rw [hfg]
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos hm, abs_pow, abs_of_nonneg (norm_nonneg _), sq]
    have h0 := hb0M p
    rw [norm_iteratedFDeriv_zero] at h0
    have h1 : (1 + ‖p‖) ^ M * (2 * Real.pi * |G| * m * (‖g p‖ * ‖g p‖)) =
        (2 * Real.pi * |G| * m * ‖g p‖) * ((1 + ‖p‖) ^ M * ‖g p‖) := by ring
    rw [h1]
    have h2 : (2 * Real.pi * |G| * m * ‖g p‖) * ((1 + ‖p‖) ^ M * ‖g p‖) ≤
        (2 * Real.pi * |G| * m * C0) * C0M :=
      mul_le_mul (by gcongr; exact hg0_le p) h0 (by positivity) (by positivity)
    linarith [mul_nonneg (by positivity : 0 ≤ |G| * m * C0) hC1M]
  · unfold dipoleWeight
    rw [hfg, abs_mul, abs_neg, abs_mul, abs_of_pos hm]
    have him : |((starRingEnd ℂ) (g p) * fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))).im| ≤
        ‖g p‖ * ‖fderiv ℝ (⇑g) p‖ := by
      calc |((starRingEnd ℂ) (g p) * fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))).im|
          ≤ ‖(starRingEnd ℂ) (g p) * fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))‖ :=
            Complex.abs_im_le_norm _
        _ = ‖g p‖ * ‖fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))‖ := by
            rw [norm_mul, Complex.norm_conj]
        _ ≤ ‖g p‖ * (‖fderiv ℝ (⇑g) p‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (⇑g) p).le_opNorm _) (norm_nonneg _)
        _ = ‖g p‖ * ‖fderiv ℝ (⇑g) p‖ := by
            have h1 : ‖(EuclideanSpace.single j (1 : ℝ) : PauliJordan.Momentum)‖ = 1 := by
              have hsq : ‖(EuclideanSpace.single j (1 : ℝ) : PauliJordan.Momentum)‖ ^ 2 = 1 := by
                rw [PiLp.norm_sq_eq_of_L2]
                fin_cases j <;> simp [Fin.sum_univ_three]
              nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ) : PauliJordan.Momentum)]
            rw [h1, mul_one]
    have h1M := hb1M p
    rw [norm_iteratedFDeriv_one] at h1M
    have hmul : (1 + ‖p‖) ^ M * (|G| * m *
        |((starRingEnd ℂ) (g p) * fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))).im|) ≤
        (|G| * m * C0) * C1M := by
      calc (1 + ‖p‖) ^ M * (|G| * m *
              |((starRingEnd ℂ) (g p) * fderiv ℝ (⇑g) p (EuclideanSpace.single j (1 : ℝ))).im|)
          ≤ (1 + ‖p‖) ^ M * (|G| * m * (‖g p‖ * ‖fderiv ℝ (⇑g) p‖)) := by
            gcongr
        _ = (|G| * m * ‖g p‖) * ((1 + ‖p‖) ^ M * ‖fderiv ℝ (⇑g) p‖) := by ring
        _ ≤ (|G| * m * C0) * C1M :=
            mul_le_mul (by gcongr; exact hg0_le p) h1M (by positivity) (by positivity)
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * |G| * m * C0) hC0M]

private theorem integrable_poly_weight_massShell (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * |w p| ≤ C) (k : ℕ) :
    Integrable (fun p : PauliJordan.Momentum => |w p| * (1 + ‖p‖) ^ k) (massShellMeasure m hm) := by
  obtain ⟨C, hC0, hC⟩ := hw_dec (k + 4)
  have hint4 : Integrable (fun p : PauliJordan.Momentum => 1 / (1 + ‖p‖) ^ 4) volume := by
    have h := integrable_one_add_norm (E := PauliJordan.Momentum) (μ := volume) (r := 4)
      (by simp; norm_num)
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hpos : 0 < 1 + ‖p‖ := by positivity
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      one_div]
  have hint_vol : Integrable (fun p : PauliJordan.Momentum => |w p| * (1 + ‖p‖) ^ k) volume := by
    refine (hint4.const_mul C).mono'
      (hw_cont.abs.mul ((continuous_const.add continuous_norm).pow k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    have hpos : 0 < (1 + ‖p‖) ^ 4 := by positivity
    rw [mul_one_div, le_div_iff₀ hpos]
    calc |w p| * (1 + ‖p‖) ^ k * (1 + ‖p‖) ^ 4
        = (1 + ‖p‖) ^ (k + 4) * |w p| := by rw [pow_add]; ring
      _ ≤ C := hC p
  exact (hint_vol.smul_measure ENNReal.ofReal_lt_top.ne).mono_measure
    (massShellMeasure_le_smul_volume m hm)

private theorem hasFDerivAt_parametric_integral (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * |w p| ≤ C)
    {G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hG : Function.HasTemperateGrowth G)
    (x₀ : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ =>
        ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, x) ∂(massShellMeasure m hm))
      (∫ p : PauliJordan.Momentum,
        w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x₀ ∂(massShellMeasure m hm))
      x₀ := by
  have hu_cont : Continuous (modeVelocity4 m hm) := by
    refine continuous_pi fun μ => ?_
    fin_cases μ
    · exact (onShellEnergy_contDiff m hm).continuous.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg.div_const m
  obtain ⟨k0, C0, hC0, hb0⟩ := hasTemperateGrowth_slice_bound hG 0
  obtain ⟨k1, C1, hC1, hb1⟩ := hasTemperateGrowth_slice_bound hG 1
  let A : ℝ := 1 + 1 / m
  let R0 : ℝ := 1 + A + ‖x₀‖ + 1
  have hux_le : ∀ (p : PauliJordan.Momentum) (x : Fin 4 → ℝ), x ∈ Metric.ball x₀ 1 →
      1 + ‖modeVelocity4 m hm p‖ + ‖x‖ ≤ R0 * (1 + ‖p‖) := fun p x hx => by
    have hx_bd : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_sub_norm_le x x₀
      linarith
    have hu_bd := modeVelocity4_norm_le m hm p
    dsimp only [R0, A]
    nlinarith [norm_nonneg p, norm_nonneg x₀, one_div_pos.mpr hm]
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable
      (fun p : PauliJordan.Momentum => w p * G (modeVelocity4 m hm p, x))
      (massShellMeasure m hm) :=
    Filter.Eventually.of_forall fun x =>
      (hw_cont.mul (hG.1.continuous.comp (hu_cont.prodMk continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (fun p : PauliJordan.Momentum => w p * G (modeVelocity4 m hm p, x₀))
      (massShellMeasure m hm) := by
    refine ((integrable_poly_weight_massShell m hm hw_cont hw_dec k0).const_mul
      (C0 * R0 ^ k0)).mono' (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h0 := hb0 (modeVelocity4 m hm p) x₀
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have hle := hux_le p x₀ (Metric.mem_ball_self zero_lt_one)
    calc |w p| * |G (modeVelocity4 m hm p, x₀)|
        ≤ |w p| * (C0 * (1 + ‖modeVelocity4 m hm p‖ + ‖x₀‖) ^ k0) :=
          mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      _ ≤ |w p| * (C0 * (R0 * (1 + ‖p‖)) ^ k0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hle k0) hC0) (abs_nonneg _)
      _ = C0 * R0 ^ k0 * (|w p| * (1 + ‖p‖) ^ k0) := by rw [mul_pow]; ring
  have hF'_meas : AEStronglyMeasurable (fun p : PauliJordan.Momentum =>
      w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x₀) (massShellMeasure m hm) := by
    let inr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
      (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
    have hfd_eq : (fun p : PauliJordan.Momentum =>
        w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x₀) =
        fun p => w p • (fderiv ℝ G (modeVelocity4 m hm p, x₀)).comp inr := by
      funext p
      have hcomp := (hG.1.differentiable (by simp) (modeVelocity4 m hm p, x₀)).hasFDerivAt.comp
        x₀ (hasFDerivAt_pair_inr (modeVelocity4 m hm p) x₀)
      change HasFDerivAt (fun z => G (modeVelocity4 m hm p, z)) _ x₀ at hcomp
      rw [hcomp.fderiv]
    rw [hfd_eq]
    have hc : Continuous (fun p : PauliJordan.Momentum =>
        w p • (fderiv ℝ G (modeVelocity4 m hm p, x₀)).comp inr) :=
      hw_cont.smul ((ContinuousLinearMap.compL ℝ (Fin 4 → ℝ) ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ℝ).flip
        inr |>.continuous.comp ((hG.1.continuous_fderiv (by simp)).comp
          (hu_cont.prodMk continuous_const)))
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable (fun p : PauliJordan.Momentum =>
      C1 * R0 ^ k1 * (|w p| * (1 + ‖p‖) ^ k1)) (massShellMeasure m hm) :=
    (integrable_poly_weight_massShell m hm hw_cont hw_dec k1).const_mul (C1 * R0 ^ k1)
  have hbound : ∀ᵐ p ∂(massShellMeasure m hm), ∀ x ∈ Metric.ball x₀ 1,
      ‖w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x‖ ≤
        C1 * R0 ^ k1 * (|w p| * (1 + ‖p‖) ^ k1) :=
    Filter.Eventually.of_forall fun p x hx => by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hb1 (modeVelocity4 m hm p) x
      rw [norm_iteratedFDeriv_one] at h1
      have hle := hux_le p x hx
      calc |w p| * ‖fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x‖
          ≤ |w p| * (C1 * (1 + ‖modeVelocity4 m hm p‖ + ‖x‖) ^ k1) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |w p| * (C1 * (R0 * (1 + ‖p‖)) ^ k1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hle k1) hC1) (abs_nonneg _)
        _ = C1 * R0 ^ k1 * (|w p| * (1 + ‖p‖) ^ k1) := by rw [mul_pow]; ring
  have hdiff : ∀ᵐ p ∂(massShellMeasure m hm), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun z => w p * G (modeVelocity4 m hm p, z))
        (w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x) x :=
    Filter.Eventually.of_forall fun p x _ => by
      have hd_z : DifferentiableAt ℝ (fun z => G (modeVelocity4 m hm p, z)) x :=
        ((hG.1.differentiable (by simp) (modeVelocity4 m hm p, x)).hasFDerivAt.comp x
          (hasFDerivAt_pair_inr (modeVelocity4 m hm p) x)).differentiableAt
      exact hd_z.hasFDerivAt.const_mul (w p)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x p => w p * G (modeVelocity4 m hm p, x))
    (F' := fun x p => w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x)
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff

private theorem contDiff_and_pd_parametric_integral (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * |w p| ≤ C)
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hK : Function.HasTemperateGrowth K) :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ =>
      ∫ p : PauliJordan.Momentum, w p * K (modeVelocity4 m hm p, x) ∂(massShellMeasure m hm)) ∧
    (∀ (c : Fin 4) (x : Fin 4 → ℝ),
      pd c (fun z : Fin 4 → ℝ =>
        ∫ p : PauliJordan.Momentum, w p * K (modeVelocity4 m hm p, z) ∂(massShellMeasure m hm)) x =
      ∫ p : PauliJordan.Momentum,
        w p * pd c (fun z => K (modeVelocity4 m hm p, z)) x ∂(massShellMeasure m hm)) := by
  have hu_cont : Continuous (modeVelocity4 m hm) := by
    refine continuous_pi fun μ => ?_
    fin_cases μ
    · exact (onShellEnergy_contDiff m hm).continuous.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg.div_const m
  have hpd_gen : ∀ (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ) (hG : Function.HasTemperateGrowth G)
      (c : Fin 4) (x : Fin 4 → ℝ),
      pd c (fun z : Fin 4 → ℝ =>
        ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, z) ∂(massShellMeasure m hm)) x =
      ∫ p : PauliJordan.Momentum,
        w p * pd c (fun z => G (modeVelocity4 m hm p, z)) x ∂(massShellMeasure m hm) := by
    intro G hG c x
    have hd := hasFDerivAt_parametric_integral m hm hw_cont hw_dec hG x
    unfold pd
    rw [hd.fderiv]
    let ev : ((Fin 4 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))
    have hint' : Integrable (fun p : PauliJordan.Momentum =>
        w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x) (massShellMeasure m hm) := by
      obtain ⟨k1, C1, hC1, hb1⟩ := hasTemperateGrowth_slice_bound hG 1
      let A : ℝ := 1 + 1 / m
      let R0 : ℝ := 1 + A + ‖x‖ + 1
      let inr : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
        (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))
      have hfd_eq : (fun p : PauliJordan.Momentum =>
          w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x) =
          fun p => w p • (fderiv ℝ G (modeVelocity4 m hm p, x)).comp inr := by
        funext p
        have hcomp := (hG.1.differentiable (by simp) (modeVelocity4 m hm p, x)).hasFDerivAt.comp
          x ((hasFDerivAt_const (modeVelocity4 m hm p) x).prodMk (hasFDerivAt_id x))
        change HasFDerivAt (fun z => G (modeVelocity4 m hm p, z)) _ x at hcomp
        rw [hcomp.fderiv]
      have hmeas : AEStronglyMeasurable (fun p : PauliJordan.Momentum =>
          w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x) (massShellMeasure m hm) := by
        rw [hfd_eq]
        exact (hw_cont.smul ((ContinuousLinearMap.compL ℝ (Fin 4 → ℝ)
          ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ℝ).flip inr |>.continuous.comp
            ((hG.1.continuous_fderiv (by simp)).comp
              (hu_cont.prodMk continuous_const)))).aestronglyMeasurable
      refine ((integrable_poly_weight_massShell m hm hw_cont hw_dec k1).const_mul
        (C1 * R0 ^ k1)).mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hb1 (modeVelocity4 m hm p) x
      rw [norm_iteratedFDeriv_one] at h1
      have hle : 1 + ‖modeVelocity4 m hm p‖ + ‖x‖ ≤ R0 * (1 + ‖p‖) := by
        have hu_bd := modeVelocity4_norm_le m hm p
        dsimp only [R0, A]
        nlinarith [norm_nonneg p, norm_nonneg x, one_div_pos.mpr hm]
      calc |w p| * ‖fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x‖
          ≤ |w p| * (C1 * (1 + ‖modeVelocity4 m hm p‖ + ‖x‖) ^ k1) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |w p| * (C1 * (R0 * (1 + ‖p‖)) ^ k1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hle k1) hC1) (abs_nonneg _)
        _ = C1 * R0 ^ k1 * (|w p| * (1 + ‖p‖) ^ k1) := by rw [mul_pow]; ring
    change ev (∫ p : PauliJordan.Momentum,
        w p • fderiv ℝ (fun z => G (modeVelocity4 m hm p, z)) x ∂(massShellMeasure m hm)) = _
    rw [← ContinuousLinearMap.integral_comp_comm ev hint']
    rfl
  have hcont_all : ∀ (n : ℕ) (G : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ),
      Function.HasTemperateGrowth G →
      ContDiff ℝ n (fun x : Fin 4 → ℝ =>
        ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, x) ∂(massShellMeasure m hm)) := by
    intro n
    induction n with
    | zero =>
      intro G hG
      simp only [Nat.cast_zero, contDiff_zero]
      exact (show Differentiable ℝ _ from
        fun x => (hasFDerivAt_parametric_integral m hm hw_cont hw_dec hG x).differentiableAt).continuous
    | succ n ih =>
      intro G hG
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hasFDerivAt_parametric_integral m hm hw_cont hw_dec hG x).differentiableAt,
        by simp, ?_⟩
      have hfd_eq : fderiv ℝ (fun x : Fin 4 → ℝ =>
          ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, x) ∂(massShellMeasure m hm)) =
          fun x => ∑ c : Fin 4,
            (pd c (fun z =>
              ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, z)
                ∂(massShellMeasure m hm)) x) •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c) := by
        funext x
        ext v
        have hv : v = ∑ c : Fin 4, v c • Pi.single c (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        simp [Fin.sum_univ_four, pd]
        ring
      rw [hfd_eq]
      refine ContDiff.sum fun c _ => ?_
      change ContDiff ℝ n ((fun x => pd c (fun z =>
          ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, z)
            ∂(massShellMeasure m hm)) x) •
        (fun _ : Fin 4 → ℝ => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c))
      refine ContDiff.smul ?_ contDiff_const
      have hpd_fn : pd c (fun z : Fin 4 → ℝ =>
          ∫ p : PauliJordan.Momentum, w p * G (modeVelocity4 m hm p, z) ∂(massShellMeasure m hm)) =
          fun x => ∫ p : PauliJordan.Momentum,
            w p * fderiv ℝ G (modeVelocity4 m hm p, x) (0, Pi.single c (1 : ℝ))
            ∂(massShellMeasure m hm) := by
        funext x
        rw [hpd_gen G hG c x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        have hcomp := (hG.1.differentiable (by simp) (modeVelocity4 m hm p, x)).hasFDerivAt.comp
          x ((hasFDerivAt_const (modeVelocity4 m hm p) x).prodMk (hasFDerivAt_id x))
        change HasFDerivAt (fun z => G (modeVelocity4 m hm p, z)) _ x at hcomp
        dsimp only [pd]
        rw [hcomp.fderiv]
        rfl
      rw [hpd_fn]
      exact ih (fun p => fderiv ℝ G p (0, Pi.single c (1 : ℝ)))
        (hasTemperateGrowth_fderiv_apply hG (0, Pi.single c (1 : ℝ)))
  exact ⟨contDiff_infty.mpr fun n => hcont_all n K hK, hpd_gen K hK⟩

private theorem integrable_weight_mul_temperate (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |w p| ≤ C)
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hK : Function.HasTemperateGrowth K) (x : Fin 4 → ℝ) :
    Integrable (fun p => w p * K (modeVelocity4 m hm p, x)) (massShellMeasure m hm) := by
  have hu_cont : Continuous (modeVelocity4 m hm) := by
    refine continuous_pi fun μ => ?_
    fin_cases μ
    · exact (onShellEnergy_contDiff m hm).continuous.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).neg.div_const m
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg.div_const m
  obtain ⟨k0, C0, hC0, hb0⟩ := hasTemperateGrowth_slice_bound hK 0
  let R0 : ℝ := 1 + (1 + 1 / m) + ‖x‖ + 1
  refine ((integrable_poly_weight_massShell m hm hw_cont hw_dec k0).const_mul
    (C0 * R0 ^ k0)).mono'
    (hw_cont.mul (hK.1.continuous.comp (hu_cont.prodMk continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h0 := hb0 (modeVelocity4 m hm p) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  have hle : 1 + ‖modeVelocity4 m hm p‖ + ‖x‖ ≤ R0 * (1 + ‖p‖) := by
    have hu := modeVelocity4_norm_le m hm p
    dsimp only [R0]
    nlinarith [norm_nonneg p, norm_nonneg x, one_div_pos.mpr hm]
  calc |w p| * |K (modeVelocity4 m hm p, x)|
      ≤ |w p| * (C0 * (1 + ‖modeVelocity4 m hm p‖ + ‖x‖) ^ k0) :=
        mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    _ ≤ |w p| * (C0 * (R0 * (1 + ‖p‖)) ^ k0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hle k0) hC0) (abs_nonneg _)
    _ = C0 * R0 ^ k0 * (|w p| * (1 + ‖p‖) ^ k0) := by rw [mul_pow]; ring

private theorem convergentAreaGauge_eq_sum_integrals
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (x : Fin 4 → ℝ) (a : Fin 4) :
    convergentAreaGauge m hm G f x a =
      (∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) x a
        ∂(massShellMeasure m hm)) +
      ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a
        ∂(massShellMeasure m hm) := by
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let g := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑g :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp g.continuous).mul
        ((g.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hm_int := integrable_weight_mul_temperate m hm hm_cont
    (fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩)
    (smoothUnitMassGauge_pair_hasTemperateGrowth a) x
  have hd_int : ∀ j : Fin 3, Integrable (fun p =>
      dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a)
      (massShellMeasure m hm) := fun j =>
    integrable_weight_mul_temperate m hm (hd_cont j)
      (fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩)
      (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a) x
  unfold convergentAreaGauge
  rw [integral_add hm_int (integrable_finsetSum Finset.univ fun j _ => hd_int j),
    integral_finsetSum Finset.univ fun j _ => hd_int j]

private def h0Unit (u x : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  (2 / Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2)) *
    (minkowskiMat (d := 4) a b +
      2 * (minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) b b * u b))

private def hExactUnit (u x : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  (-(2 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) /
      (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) * lorentzInner x x))) *
    (minkowskiMat (d := 4) a b -
      2 * (minkowskiMat (d := 4) a a * x a) * (minkowskiMat (d := 4) b b * x b) /
        lorentzInner x x)

private theorem pd_lorentzInner_self (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun z => lorentzInner z z) x = 2 * (minkowskiMat (d := 4) c c * x c) := by
  have hexp : (fun z : Fin 4 → ℝ => lorentzInner z z) =
      fun z => -(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    funext z
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num; ring
  have hL : HasFDerivAt (fun z : Fin 4 → ℝ => lorentzInner z z)
      ((-2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
        (2 * x 3) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)) x := by
    rw [hexp]
    have hp : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ => z i ^ 2)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) i) x := fun i => by
      simpa [pow_one, mul_comm, smul_smul] using
        ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)).pow 2
    have h0 := (hp 0).neg
    have h0' : HasFDerivAt (fun z : Fin 4 → ℝ => -(z 0 ^ 2))
        ((-2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) x := by
      convert h0 using 1; ext v; simp
    exact ((h0'.add (hp 1)).add (hp 2)).add (hp 3)
  unfold pd
  rw [hL.fderiv]
  fin_cases c <;> simp [minkowskiMat, minkowskiDiag]

private theorem pd_lorentzInner_right (u : Fin 4 → ℝ) (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun z => lorentzInner z u) x = minkowskiMat (d := 4) c c * u c := by
  have hexp : (fun z : Fin 4 → ℝ => lorentzInner z u) =
      fun z => -(z 0 * u 0) + z 1 * u 1 + z 2 * u 2 + z 3 * u 3 := by
    funext z
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have hL : HasFDerivAt (fun z : Fin 4 → ℝ => lorentzInner z u)
      ((-u 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) +
        (u 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4) +
        (u 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) +
        (u 3) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)) x := by
    rw [hexp]
    have h0 : HasFDerivAt (fun z : Fin 4 → ℝ => -(z 0 * u 0))
        ((-u 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) x := by
      have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).hasFDerivAt
        (x := x)).mul_const (u 0)).neg
      rw [← neg_smul] at h
      exact h
    have h1 : HasFDerivAt (fun z : Fin 4 → ℝ => z 1 * u 1)
        ((u 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).hasFDerivAt
        (x := x)).mul_const (u 1)
    have h2 : HasFDerivAt (fun z : Fin 4 → ℝ => z 2 * u 2)
        ((u 2) • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).hasFDerivAt
        (x := x)).mul_const (u 2)
    have h3 : HasFDerivAt (fun z : Fin 4 → ℝ => z 3 * u 3)
        ((u 3) • ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (3 : Fin 4)).hasFDerivAt
        (x := x)).mul_const (u 3)
    exact ((h0.add h1).add h2).add h3
  unfold pd
  rw [hL.fderiv]
  fin_cases c <;> simp [minkowskiMat, minkowskiDiag]

private theorem pd_rawUnitMassGauge_alg (s τ r sqs xa xb ua ub ηab : ℝ)
    (hs : s ≠ 0) (hr : r ≠ 0) (hsq : sqs ≠ 0) (hr2 : r ^ 2 = s + τ ^ 2) (hs2 : sqs ^ 2 = s) :
    (-((2 * ((τ / r) * ((ua * s - τ * xa) / (s * sqs))) * sqs -
        2 * (r / sqs) * (xa / sqs)) / s)) * xb +
      (-(2 * (r / sqs) / sqs)) * ηab -
      (2 * ((sqs / r) * ((ua * s - τ * xa) / (s * sqs)))) * ub =
    (-(2 * r / s)) * ηab +
      (2 * (s + 2 * τ ^ 2) / (r * s ^ 2)) * xa * xb +
      (2 * τ / (r * s)) * (ub * xa - ua * xb) -
      (2 / r) * ua * ub := by
  rcases hs2 with rfl
  have h1 : -((2 * ((τ / r) * ((ua * sqs ^ 2 - τ * xa) / (sqs ^ 2 * sqs))) * sqs -
      2 * (r / sqs) * (xa / sqs)) / sqs ^ 2) =
      (2 * r ^ 2 * xa - 2 * τ * (ua * sqs ^ 2 - τ * xa)) / (r * sqs ^ 4) := by
    field_simp [hr, hsq]; ring
  have h2 : -(2 * (r / sqs) / sqs) = -(2 * r / sqs ^ 2) := by
    field_simp [hsq]
  have h3 : 2 * ((sqs / r) * ((ua * sqs ^ 2 - τ * xa) / (sqs ^ 2 * sqs))) =
      2 * (ua * sqs ^ 2 - τ * xa) / (r * sqs ^ 2) := by
    field_simp [hr, hsq]
  rw [h1, h2, h3, hr2]
  field_simp [hr, hsq]
  ring

private theorem h0Unit_add_pureGauge_alg (s τ r xa xb ua ub ηab : ℝ)
    (hs : s ≠ 0) (hr : r ≠ 0) (hr2 : r ^ 2 = s + τ ^ 2) :
    (2 / r) * (ηab + 2 * ua * ub) +
      ((-(2 * r / s)) * ηab + (2 * (s + 2 * τ ^ 2) / (r * s ^ 2)) * xa * xb +
        (2 * τ / (r * s)) * (ub * xa - ua * xb) - (2 / r) * ua * ub +
      ((-(2 * r / s)) * ηab + (2 * (s + 2 * τ ^ 2) / (r * s ^ 2)) * xb * xa +
        (2 * τ / (r * s)) * (ua * xb - ub * xa) - (2 / r) * ub * ua)) =
    (-(2 * (s + 2 * τ ^ 2) / (r * s))) * (ηab - 2 * xa * xb / s) := by
  have h2r : 2 * r / s = 2 * r ^ 2 / (r * s) := by
    field_simp [hs, hr]
  rw [h2r, hr2]
  field_simp [hs, hr]
  ring

private theorem pd_rawUnitMassGauge (u x : Fin 4 → ℝ) (hs : 0 < lorentzInner x x)
    (a b : Fin 4) :
    let s := lorentzInner x x
    let τ := lorentzInner x u
    let r := Real.sqrt (s + τ ^ 2)
    let xa := minkowskiMat (d := 4) a a * x a
    let xb := minkowskiMat (d := 4) b b * x b
    let ua := minkowskiMat (d := 4) a a * u a
    let ub := minkowskiMat (d := 4) b b * u b
    pd a (fun z => rawUnitMassGauge u z b) x =
      (-(2 * r / s)) * minkowskiMat (d := 4) a b +
        (2 * (s + 2 * τ ^ 2) / (r * s ^ 2)) * xa * xb +
        (2 * τ / (r * s)) * (ub * xa - ua * xb) -
        (2 / r) * ua * ub := by
  intro s τ r xa xb ua ub
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hr_sq_pos : 0 < s + τ ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hw_pos : 0 < τ / Real.sqrt s + Real.sqrt (1 + (τ / Real.sqrt s) ^ 2) :=
    add_sqrt_one_add_sq_pos (τ / Real.sqrt s)
  have hru_eq : Real.sqrt (1 + (τ / Real.sqrt s) ^ 2) = r / Real.sqrt s := by
    have h1 : 1 + (τ / Real.sqrt s) ^ 2 = (s + τ ^ 2) / s := by
      have hs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      have hs_ne : s ≠ 0 := hs.ne'
      rw [div_pow, hs2]
      field_simp [hs_ne]
    rw [h1, Real.sqrt_div hr_sq_pos.le]
  have hs_diff : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
    lorentzInner_self_contDiff.differentiable (by simp) x
  have hτ_diff : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
    (lorentzInner_right_contDiff u).differentiable (by simp) x
  let φ : ℝ → ℝ := fun t => rawUnitMassGauge u (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) b
  have hpd_eq : pd a (fun z => rawUnitMassGauge u z b) x = deriv φ 0 := by
    have hraw_diff : DifferentiableAt ℝ (fun z => rawUnitMassGauge u z b) x := by
      unfold rawUnitMassGauge
      have hsq_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z)) x :=
        DifferentiableAt.comp (g := Real.sqrt) (f := fun z : Fin 4 → ℝ => lorentzInner z z) x
          (Real.hasDerivAt_sqrt hs.ne').differentiableAt hs_diff
      have hw_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ => lorentzInner z u / Real.sqrt (lorentzInner z z)) x :=
        differentiableAt_fun_div hτ_diff hsq_d hsq_pos.ne'
      have hrt_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ =>
          Real.sqrt (1 + (lorentzInner z u / Real.sqrt (lorentzInner z z)) ^ 2)) x :=
        DifferentiableAt.comp (g := Real.sqrt) x
          (Real.hasDerivAt_sqrt (by positivity)).differentiableAt
          ((differentiableAt_const 1).add (hw_d.pow 2))
      have hlog_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ =>
          Real.log (lorentzInner z u / Real.sqrt (lorentzInner z z) +
            Real.sqrt (1 + (lorentzInner z u / Real.sqrt (lorentzInner z z)) ^ 2))) x :=
        DifferentiableAt.comp (g := Real.log) x
          (Real.hasDerivAt_log hw_pos.ne').differentiableAt (hw_d.add hrt_d)
      have hxb_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => minkowskiMat (d := 4) b b * z b) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).differentiableAt.const_mul _
      have hdiv_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ =>
          2 * Real.sqrt (1 + (lorentzInner z u / Real.sqrt (lorentzInner z z)) ^ 2) /
            Real.sqrt (lorentzInner z z)) x :=
        differentiableAt_fun_div (hrt_d.const_mul 2) hsq_d hsq_pos.ne'
      exact (hdiv_d.neg.mul hxb_d).sub ((hlog_d.const_mul 2).mul (differentiableAt_const _))
    exact pd_eq_deriv_line hraw_diff a
  have hs_t : HasDerivAt (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
      (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))) (2 * xa) 0 :=
    hasDerivAt_lorentzInner_self_line x a
  have hτ_t : HasDerivAt (fun t : ℝ => lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) u)
      ua 0 :=
    hasDerivAt_lorentzInner_right_line u x a
  have hsq_t : HasDerivAt (fun t : ℝ =>
      Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ))))
      (xa / Real.sqrt s) 0 := by
    have h := hs_t.sqrt (by simpa [s] using hs.ne')
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero]
    dsimp only [s]
    field_simp [hsq_pos.ne']
  have hw_t : HasDerivAt (fun t : ℝ =>
      lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
        Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ))))
      ((ua * s - τ * xa) / (s * Real.sqrt s)) 0 := by
    have h := hτ_t.div hsq_t (by simpa [s] using hsq_pos.ne')
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have hs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    change (ua * Real.sqrt s - τ * (xa / Real.sqrt s)) / Real.sqrt s ^ 2 =
      (ua * s - τ * xa) / (s * Real.sqrt s)
    rw [hs2]
    field_simp [hsq_pos.ne', hs.ne']
    rw [hs2]
  have hrt_t : HasDerivAt (fun t : ℝ =>
      Real.sqrt (1 + (lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
        Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ)))) ^ 2))
      ((τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) 0 := by
    have hsq1 : HasDerivAt (fun t : ℝ =>
        1 + (lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
          Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ))
            (x + t • Pi.single a (1 : ℝ)))) ^ 2)
        (2 * (τ / Real.sqrt s) * ((ua * s - τ * xa) / (s * Real.sqrt s))) 0 := by
      have h := (hw_t.pow 2).const_add 1
      refine h.congr_deriv ?_
      simp only [zero_smul, add_zero]
      change (2 : ℕ) * (τ / Real.sqrt s) ^ (2 - 1) * ((ua * s - τ * xa) / (s * Real.sqrt s)) = _
      norm_num
    have h := hsq1.sqrt (by simpa [s, τ] using (by positivity : 0 < 1 + (τ / Real.sqrt s) ^ 2).ne')
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero]
    change 2 * (τ / Real.sqrt s) * ((ua * s - τ * xa) / (s * Real.sqrt s)) /
        (2 * Real.sqrt (1 + (τ / Real.sqrt s) ^ 2)) =
      (τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))
    rw [hru_eq]
    field_simp [hsq_pos.ne', hr_pos.ne']
  have hlog_t : HasDerivAt (fun t : ℝ =>
      asinhFn (lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
        Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ)))))
      ((Real.sqrt s / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) 0 := by
    let g_w : ℝ → ℝ := fun t => lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
      Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ)))
    have hg0 : g_w 0 = τ / Real.sqrt s := by simp [g_w, s, τ]
    have ha_w : HasDerivAt asinhFn ((1 + (τ / Real.sqrt s) ^ 2) ^ (-(1 : ℝ) / 2)) (g_w 0) := by
      rw [hg0]; exact hasDerivAt_asinhFn (τ / Real.sqrt s)
    have h : HasDerivAt (asinhFn ∘ g_w)
        ((1 + (τ / Real.sqrt s) ^ 2) ^ (-(1 : ℝ) / 2) *
          ((ua * s - τ * xa) / (s * Real.sqrt s))) 0 := ha_w.comp 0 hw_t
    refine h.congr_deriv ?_
    have h1 : (1 + (τ / Real.sqrt s) ^ 2) ^ (-(1 : ℝ) / 2) = Real.sqrt s / r := by
      have hp : 0 < 1 + (τ / Real.sqrt s) ^ 2 := by positivity
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hp.le,
        ← Real.sqrt_eq_rpow, hru_eq, inv_div]
    rw [h1]
  have hxb_t : HasDerivAt (fun t : ℝ =>
      minkowskiMat (d := 4) b b * (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) b)
      (minkowskiMat (d := 4) a b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) b)
        ((Pi.single a (1 : ℝ) : Fin 4 → ℝ) b) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single a (1 : ℝ) : Fin 4 → ℝ) b)).const_add
        (x b)
      simpa only [id_eq, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have h2 := h1.const_mul (minkowskiMat (d := 4) b b)
    refine h2.congr_deriv ?_
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag, Pi.single_apply]
  have hcoeff_t : HasDerivAt (fun t : ℝ =>
      -(2 * Real.sqrt (1 + (lorentzInner (x + t • Pi.single a (1 : ℝ)) u /
          Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ))
            (x + t • Pi.single a (1 : ℝ)))) ^ 2) /
        Real.sqrt (lorentzInner (x + t • Pi.single a (1 : ℝ)) (x + t • Pi.single a (1 : ℝ)))))
      (-((2 * ((τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) * Real.sqrt s -
          2 * (r / Real.sqrt s) * (xa / Real.sqrt s)) / s)) 0 := by
    have h := ((hrt_t.const_mul 2).div hsq_t (by simpa [s] using hsq_pos.ne')).neg
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero]
    change -((2 * ((τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) * Real.sqrt s -
        2 * Real.sqrt (1 + (τ / Real.sqrt s) ^ 2) * (xa / Real.sqrt s)) / Real.sqrt s ^ 2) =
      -((2 * ((τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) * Real.sqrt s -
        2 * (r / Real.sqrt s) * (xa / Real.sqrt s)) / s)
    rw [hru_eq, Real.sq_sqrt hs.le]
  have hφ_t : HasDerivAt φ
      ((-((2 * ((τ / r) * ((ua * s - τ * xa) / (s * Real.sqrt s))) * Real.sqrt s -
          2 * (r / Real.sqrt s) * (xa / Real.sqrt s)) / s)) * xb +
        (-(2 * (r / Real.sqrt s) / Real.sqrt s)) * minkowskiMat (d := 4) a b -
        (2 * ((Real.sqrt s / r) * ((ua * s - τ * xa) / (s * Real.sqrt s)))) * ub) 0 := by
    have h1 := hcoeff_t.mul hxb_t
    have h2 := (hlog_t.const_mul 2).mul_const ub
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    simp only [zero_smul, add_zero]
    dsimp only [s, τ, r, xa, xb, ua, ub]
    rw [hru_eq]
  rw [hpd_eq, hφ_t.deriv]
  exact pd_rawUnitMassGauge_alg s τ r (Real.sqrt s) xa xb ua ub (minkowskiMat (d := 4) a b)
    hs.ne' hr_pos.ne' hsq_pos.ne' (Real.sq_sqrt hr_sq_pos.le) (Real.sq_sqrt hs.le)

private theorem h0Unit_add_pureGauge_rawUnitMassGauge
    (u x : Fin 4 → ℝ) (hs : 0 < lorentzInner x x) (a b : Fin 4) :
    h0Unit u x a b + LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u) x a b =
      hExactUnit u x a b := by
  unfold h0Unit hExactUnit LinearizedAreaIdentity.pureGauge
  simp only [Matrix.of_apply]
  rw [pd_rawUnitMassGauge u x hs a b, pd_rawUnitMassGauge u x hs b a]
  have hsymm : minkowskiMat (d := 4) b a = minkowskiMat (d := 4) a b := by
    fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
  rw [hsymm]
  have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) :=
    Real.sqrt_pos.mpr hr_sq_pos
  exact h0Unit_add_pureGauge_alg (lorentzInner x x) (lorentzInner x u)
    (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2))
    (minkowskiMat (d := 4) a a * x a) (minkowskiMat (d := 4) b b * x b)
    (minkowskiMat (d := 4) a a * u a) (minkowskiMat (d := 4) b b * u b)
    (minkowskiMat (d := 4) a b) hs.ne' hr_pos.ne' (Real.sq_sqrt hr_sq_pos.le)

private theorem lorenzDiv_h0Unit_eq_zero (u : Fin 4 → ℝ) (hu : lorentzInner u u = -1)
    (x : Fin 4 → ℝ) (hs : 0 < lorentzInner x x) (d : Fin 4) :
    lorenzDiv (fun z => Matrix.of (h0Unit u z)) d x = 0 := by
  have htr : ∀ z : Fin 4 → ℝ, ∀ a b : Fin 4,
      traceReversed (fun w => Matrix.of (h0Unit u w)) z a b =
        (4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) *
          ((minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) b b * u b)) := by
    intro z a b
    unfold traceReversed metricTraceFlat h0Unit
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
        ((2 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) *
          (minkowskiMat (d := 4) i j +
            2 * (minkowskiMat (d := 4) i i * u i) * (minkowskiMat (d := 4) j j * u j))) =
        (4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) := by
      have hu_exp : -(u 0 ^ 2) + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1 := by
        rw [← hu]
        simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        norm_num; ring
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
      norm_num
      linear_combination (4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) * hu_exp
    rw [hsum]
    ring
  have hpd_invr : ∀ a : Fin 4,
      pd a (fun z => 4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x =
        (-4 / (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2)) ^ 3) *
          (minkowskiMat (d := 4) a a * x a +
            lorentzInner x u * (minkowskiMat (d := 4) a a * u a)) := by
    intro a
    have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
    have hr_pos : 0 < Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) :=
      Real.sqrt_pos.mpr hr_sq_pos
    let φ : ℝ → ℝ := fun t =>
      4 / Real.sqrt (lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
          (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) +
        lorentzInner (x + t • (Pi.single a (1 : ℝ) : Fin 4 → ℝ)) u ^ 2)
    have hs_diff : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
      lorentzInner_self_contDiff.differentiable (by simp) x
    have hτ_diff : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
      (lorentzInner_right_contDiff u).differentiable (by simp) x
    have hrt_d : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
      DifferentiableAt.comp (g := Real.sqrt)
        (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) x
        (Real.hasDerivAt_sqrt hr_sq_pos.ne').differentiableAt (hs_diff.add (hτ_diff.pow 2))
    have hfd : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => 4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
      differentiableAt_fun_div (differentiableAt_const 4) hrt_d hr_pos.ne'
    have hpd_eq : pd a (fun z => 4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x =
        deriv φ 0 := pd_eq_deriv_line hfd a
    have hs_t := hasDerivAt_lorentzInner_self_line x a
    have hτ_t := hasDerivAt_lorentzInner_right_line u x a
    have hr_t := (hs_t.add (hτ_t.pow 2)).sqrt (by simpa using hr_sq_pos.ne')
    have hφ_t : HasDerivAt φ _ 0 :=
      (hasDerivAt_const 0 (4 : ℝ)).div hr_t (by simpa using hr_pos.ne')
    rw [hpd_eq, hφ_t.deriv]
    simp only [Pi.add_apply, Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub,
      pow_one]
    field_simp [hr_pos.ne']
    ring
  unfold lorenzDiv
  have hfun : ∀ a : Fin 4,
      (fun y => traceReversed (fun w => Matrix.of (h0Unit u w)) y a d) =
        fun y => (4 / Real.sqrt (lorentzInner y y + lorentzInner y u ^ 2)) *
          ((minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) d d * u d)) := fun a =>
    funext fun y => htr y a d
  simp_rw [hfun]
  have hpd_mul : ∀ a ρ : Fin 4,
      pd ρ (fun y => (4 / Real.sqrt (lorentzInner y y + lorentzInner y u ^ 2)) *
          ((minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) d d * u d))) x =
        pd ρ (fun y => 4 / Real.sqrt (lorentzInner y y + lorentzInner y u ^ 2)) x *
          ((minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) d d * u d)) := by
    intro a ρ
    have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
    have hs_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
      lorentzInner_self_contDiff.differentiable (by simp) x
    have hτ_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
      (lorentzInner_right_contDiff u).differentiable (by simp) x
    have hrt_d : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
      DifferentiableAt.comp (g := Real.sqrt)
        (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) x
        (Real.hasDerivAt_sqrt hr_sq_pos.ne').differentiableAt (hs_d.add (hτ_d.pow 2))
    have hfd : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => 4 / Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
      differentiableAt_fun_div (differentiableAt_const 4) hrt_d (Real.sqrt_pos.mpr hr_sq_pos).ne'
    have hmul := pd_const_mul ((minkowskiMat (d := 4) a a * u a) *
      (minkowskiMat (d := 4) d d * u d)) hfd ρ
    simpa [mul_comm] using hmul
  simp_rw [hpd_mul, hpd_invr]
  have hu_exp : -(u 0 ^ 2) + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1 := by
    rw [← hu]
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num; ring
  have hτ_exp : lorentzInner x u = -(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3 := by
    simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  fin_cases d <;>
    simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, Fin.reduceEq,
      ite_true, ite_false] <;>
    norm_num <;>
    rw [hτ_exp]
  · linear_combination
      (4 / Real.sqrt (lorentzInner x x + (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) ^ 2) ^ 3) *
        (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) * u 0 * hu_exp
  · linear_combination
      (-4 / Real.sqrt (lorentzInner x x + (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) ^ 2) ^ 3) *
        (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) * u 1 * hu_exp
  · linear_combination
      (-4 / Real.sqrt (lorentzInner x x + (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) ^ 2) ^ 3) *
        (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) * u 2 * hu_exp
  · linear_combination
      (-4 / Real.sqrt (lorentzInner x x + (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) ^ 2) ^ 3) *
        (-(x 0 * u 0) + x 1 * u 1 + x 2 * u 2 + x 3 * u 3) * u 3 * hu_exp

private def exactLorenzDiv (u x : Fin 4 → ℝ) (d : Fin 4) : ℝ :=
  8 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) /
    (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) * lorentzInner x x ^ 2) *
    (minkowskiMat (d := 4) d d * x d)

private theorem lorenzDiv_hExactUnit_eq (u x : Fin 4 → ℝ) (hs : 0 < lorentzInner x x) (d : Fin 4) :
    lorenzDiv (fun z => Matrix.of (hExactUnit u z)) d x = exactLorenzDiv u x d := by
  let F : (Fin 4 → ℝ) → ℝ := fun z =>
    4 * (lorentzInner z z + 2 * lorentzInner z u ^ 2) /
      (Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z ^ 2)
  have htr : ∀ z : Fin 4 → ℝ, 0 < lorentzInner z z → ∀ a b : Fin 4,
      traceReversed (fun w => Matrix.of (hExactUnit u w)) z a b =
        F z * (minkowskiMat (d := 4) a a * z a) * (minkowskiMat (d := 4) b b * z b) := by
    intro z hsz a b
    unfold traceReversed metricTraceFlat hExactUnit
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, F]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
        ((-(2 * (lorentzInner z z + 2 * lorentzInner z u ^ 2) /
            (Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z))) *
          (minkowskiMat (d := 4) i j -
            2 * (minkowskiMat (d := 4) i i * z i) * (minkowskiMat (d := 4) j j * z j) /
              lorentzInner z z)) =
        -(4 * (lorentzInner z z + 2 * lorentzInner z u ^ 2) /
          (Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z)) := by
      have hz_exp : -(z 0 ^ 2) + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = lorentzInner z z := by
        simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
          Fin.sum_univ_four]
        norm_num; ring
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
      norm_num
      field_simp [hsz.ne']
      nlinarith [hz_exp]
    rw [hsum]
    field_simp [hsz.ne']
    ring
  have hU : IsOpen {z : Fin 4 → ℝ | 0 < lorentzInner z z} := isOpen_lorentzInner_gt 0
  have hF_diff : DifferentiableAt ℝ F x := by
    have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
    have hs_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
      lorentzInner_self_contDiff.differentiable (by simp) x
    have hτ_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
      (lorentzInner_right_contDiff u).differentiable (by simp) x
    have hnum_d : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => 4 * (lorentzInner z z + 2 * lorentzInner z u ^ 2)) x :=
      (hs_d.add ((hτ_d.pow 2).const_mul 2)).const_mul 4
    have hrt_d : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
      DifferentiableAt.comp (g := Real.sqrt)
        (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) x
        (Real.hasDerivAt_sqrt hr_sq_pos.ne').differentiableAt (hs_d.add (hτ_d.pow 2))
    have hden_d : DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ =>
          Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z ^ 2) x :=
      hrt_d.mul (hs_d.pow 2)
    exact differentiableAt_fun_div hnum_d hden_d
      (mul_ne_zero (Real.sqrt_pos.mpr hr_sq_pos).ne' (pow_ne_zero 2 hs.ne'))
  have hEuler : ∑ a : Fin 4, x a * pd a F x = -3 * F x := by
    have hhom : ∀ t : ℝ, 0 < t → F (t • x) = t ^ (-3 : ℤ) * F x := fun t ht => by
      have hli_s : lorentzInner (t • x) (t • x) = t ^ 2 * lorentzInner x x := by
        simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
          Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
        norm_num; ring
      have hli_u : lorentzInner (t • x) u = t * lorentzInner x u := by
        simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
          Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
        norm_num; ring
      dsimp only [F]
      rw [hli_s, hli_u]
      have hrt : Real.sqrt (t ^ 2 * lorentzInner x x + (t * lorentzInner x u) ^ 2) =
          t * Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) := by
        rw [show t ^ 2 * lorentzInner x x + (t * lorentzInner x u) ^ 2 =
            t ^ 2 * (lorentzInner x x + lorentzInner x u ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
      rw [hrt, _root_.zpow_neg, zpow_ofNat]
      field_simp [ht.ne', hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < lorentzInner x x + lorentzInner x u ^ 2)).ne']
    have hline : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h1 := (show HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) by
      simpa using hF_diff.hasFDerivAt).comp_hasDerivAt (1 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ => t ^ (-3 : ℤ) * F x) (-3 * F x) 1 := by
      have h := (hasDerivAt_zpow (-3 : ℤ) (1 : ℝ) (Or.inl one_ne_zero)).mul_const (F x)
      simpa using h
    have hev : (fun t : ℝ => F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t => t ^ (-3 : ℤ) * F x := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
      exact hhom t ht
    have hEq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hsum : fderiv ℝ F x x = ∑ a : Fin 4, x a * pd a F x := by
      have hx : x = ∑ a : Fin 4, x a • Pi.single a (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => arg 2; rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; rfl
    rw [← hsum]
    exact hEq
  unfold lorenzDiv
  have hpd_tr : ∀ a ρ : Fin 4,
      pd ρ (fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a d) x =
        pd ρ (fun y => F y * (minkowskiMat (d := 4) a a * y a) *
          (minkowskiMat (d := 4) d d * y d)) x := fun a ρ => by
    have hev : (fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a d) =ᶠ[𝓝 x]
        fun y => F y * (minkowskiMat (d := 4) a a * y a) * (minkowskiMat (d := 4) d d * y d) := by
      filter_upwards [hU.mem_nhds hs] with y hy
      exact htr y hy a d
    unfold pd
    rw [hev.fderiv_eq]
  simp_rw [hpd_tr]
  have hpd_prod : ∀ a ρ : Fin 4,
      pd ρ (fun y => F y * (minkowskiMat (d := 4) a a * y a) *
          (minkowskiMat (d := 4) d d * y d)) x =
        pd ρ F x * (minkowskiMat (d := 4) a a * x a) * (minkowskiMat (d := 4) d d * x d) +
        F x * minkowskiMat (d := 4) ρ a * (minkowskiMat (d := 4) d d * x d) +
        F x * (minkowskiMat (d := 4) a a * x a) * minkowskiMat (d := 4) ρ d := by
    intro a ρ
    have ha_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => minkowskiMat (d := 4) a a * y a) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).differentiableAt.const_mul _
    have hd_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => minkowskiMat (d := 4) d d * y d) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) d).differentiableAt.const_mul _
    have hpd_coord : ∀ i : Fin 4,
        pd ρ (fun y : Fin 4 → ℝ => minkowskiMat (d := 4) i i * y i) x = minkowskiMat (d := 4) ρ i := by
      intro i
      have hL : HasFDerivAt (fun y : Fin 4 → ℝ => minkowskiMat (d := 4) i i * y i)
          ((minkowskiMat (d := 4) i i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := by
        simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
          (x := x)).const_mul _
      unfold pd
      rw [hL.fderiv]
      fin_cases ρ <;> fin_cases i <;> simp [minkowskiMat, minkowskiDiag]
    have hpm1 : pd ρ (fun y => F y * (minkowskiMat (d := 4) a a * y a) *
        (minkowskiMat (d := 4) d d * y d)) x =
        pd ρ (fun y => F y * (minkowskiMat (d := 4) a a * y a)) x *
          (minkowskiMat (d := 4) d d * x d) +
        (F x * (minkowskiMat (d := 4) a a * x a)) *
          pd ρ (fun y => minkowskiMat (d := 4) d d * y d) x :=
      pd_mul (show DifferentiableAt ℝ (fun y => F y * (minkowskiMat (d := 4) a a * y a)) x from
        hF_diff.mul ha_d) hd_d ρ
    have hpm2 : pd ρ (fun y => F y * (minkowskiMat (d := 4) a a * y a)) x =
        pd ρ F x * (minkowskiMat (d := 4) a a * x a) +
        F x * pd ρ (fun y => minkowskiMat (d := 4) a a * y a) x :=
      pd_mul hF_diff ha_d ρ
    rw [hpm1, hpm2, hpd_coord a, hpd_coord d]
    ring
  simp_rw [hpd_prod]
  have hdiag_sum : ∑ a : Fin 4, ∑ ρ : Fin 4, minkowskiMat (d := 4) a ρ *
      (pd ρ F x * (minkowskiMat (d := 4) a a * x a) * (minkowskiMat (d := 4) d d * x d) +
        F x * minkowskiMat (d := 4) ρ a * (minkowskiMat (d := 4) d d * x d) +
        F x * (minkowskiMat (d := 4) a a * x a) * minkowskiMat (d := 4) ρ d) =
      (∑ a : Fin 4, x a * pd a F x) * (minkowskiMat (d := 4) d d * x d) +
        5 * F x * (minkowskiMat (d := 4) d d * x d) := by
    fin_cases d <;>
      simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag] <;>
      ring
  rw [hdiag_sum, hEuler]
  unfold exactLorenzDiv
  dsimp only [F]
  ring

private theorem lorenzDiv_pureGauge_rawUnitMassGauge (u : Fin 4 → ℝ) (hu : lorentzInner u u = -1)
    (x : Fin 4 → ℝ) (hs : 0 < lorentzInner x x) (d : Fin 4) :
    lorenzDiv (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) d x = exactLorenzDiv u x d := by
  have hU : IsOpen {z : Fin 4 → ℝ | 0 < lorentzInner z z} := isOpen_lorentzInner_gt 0
  have hpg_eq : ∀ z : Fin 4 → ℝ, 0 < lorentzInner z z →
      LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u) z =
        Matrix.of (hExactUnit u z) - Matrix.of (h0Unit u z) := fun z hsz => by
    ext a b
    have h := h0Unit_add_pureGauge_rawUnitMassGauge u z hsz a b
    simp only [Matrix.sub_apply, Matrix.of_apply]
    linarith
  have htr_sub : ∀ z : Fin 4 → ℝ, 0 < lorentzInner z z → ∀ a b : Fin 4,
      traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) z a b =
        traceReversed (fun w => Matrix.of (hExactUnit u w)) z a b -
          traceReversed (fun w => Matrix.of (h0Unit u w)) z a b := by
    intro z hsz a b
    unfold traceReversed metricTraceFlat
    rw [hpg_eq z hsz]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hs_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
    lorentzInner_self_contDiff.differentiable (by simp) x
  have hτ_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
    (lorentzInner_right_contDiff u).differentiable (by simp) x
  have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
  have hrt_d : DifferentiableAt ℝ
      (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
    DifferentiableAt.comp (g := Real.sqrt)
      (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) x
      (Real.hasDerivAt_sqrt hr_sq_pos.ne').differentiableAt (hs_d.add (hτ_d.pow 2))
  have hdiff_h0 : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun y => traceReversed (fun w => Matrix.of (h0Unit u w)) y a b) x := by
    intro a b
    have h0_d : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => h0Unit u y i j) x := fun i j =>
      (differentiableAt_fun_div (differentiableAt_const 2) hrt_d
        (Real.sqrt_pos.mpr hr_sq_pos).ne').mul (differentiableAt_const _)
    unfold traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (h0_d a b).sub ((((differentiableAt_const _).mul
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_const _).mul (h0_d i j)))).mul (differentiableAt_const _))
  have hdiff_hE : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a b) x := by
    intro a b
    have hnum_d : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ => 2 * (lorentzInner y y + 2 * lorentzInner y u ^ 2)) x :=
      (hs_d.add ((hτ_d.pow 2).const_mul 2)).const_mul 2
    have hden_d : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ =>
          Real.sqrt (lorentzInner y y + lorentzInner y u ^ 2) * lorentzInner y y) x :=
      hrt_d.mul hs_d
    have hpref_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
        -(2 * (lorentzInner y y + 2 * lorentzInner y u ^ 2) /
          (Real.sqrt (lorentzInner y y + lorentzInner y u ^ 2) * lorentzInner y y))) x :=
      (differentiableAt_fun_div hnum_d hden_d
        (mul_ne_zero (Real.sqrt_pos.mpr hr_sq_pos).ne' hs.ne')).neg
    have hE_d : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y => hExactUnit u y i j) x := fun i j => by
      have hij_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
          2 * (minkowskiMat (d := 4) i i * y i) * (minkowskiMat (d := 4) j j * y j)) x :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt.const_mul
          _).const_mul 2).mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).differentiableAt.const_mul _)
      exact hpref_d.mul ((differentiableAt_const _).sub (differentiableAt_fun_div hij_d hs_d hs.ne'))
    unfold traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (hE_d a b).sub ((((differentiableAt_const _).mul
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (differentiableAt_const _).mul (hE_d i j)))).mul (differentiableAt_const _))
  have hstep : lorenzDiv (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) d x =
      lorenzDiv (fun w => Matrix.of (hExactUnit u w)) d x -
        lorenzDiv (fun w => Matrix.of (h0Unit u w)) d x := by
    unfold lorenzDiv
    have hpd_eq : ∀ a ρ : Fin 4,
        pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) y a d) x =
          pd ρ (fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a d) x -
          pd ρ (fun y => traceReversed (fun w => Matrix.of (h0Unit u w)) y a d) x := fun a ρ => by
      have hev : (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) y a d) =ᶠ[𝓝 x]
          fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a d -
            traceReversed (fun w => Matrix.of (h0Unit u w)) y a d := by
        filter_upwards [hU.mem_nhds hs] with y hy
        exact htr_sub y hy a d
      have h1 : pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) y a d) x =
          pd ρ (fun y => traceReversed (fun w => Matrix.of (hExactUnit u w)) y a d -
            traceReversed (fun w => Matrix.of (h0Unit u w)) y a d) x := by
        unfold pd; rw [hev.fderiv_eq]
      rw [h1, pd_sub (hdiff_hE a d) (hdiff_h0 a d)]
    simp_rw [hpd_eq, mul_sub, Finset.sum_sub_distrib]
  rw [hstep, lorenzDiv_hExactUnit_eq u x hs d, lorenzDiv_h0Unit_eq_zero u hu x hs d, sub_zero]

private theorem exactLorenzDiv_dipole_bound (u : Fin 4 → ℝ) (j : Fin 3) {R : ℝ} (hR : 0 < R) :
    |pd j.succ (fun z => exactLorenzDiv u z 1) ![0, R, 0, 0]| ≤
      64 * (1 + ‖u‖) ^ 3 / R ^ 3 := by
  let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
  have he1_s : lorentzInner e1 e1 = 1 := by
    simp [e1, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hhom : ∀ x : Fin 4 → ℝ, 0 < lorentzInner x x →
      exactLorenzDiv u (R • x) 1 = R⁻¹ ^ 2 * exactLorenzDiv u x 1 := fun x hsx => by
    have hli_s : lorentzInner (R • x) (R • x) = R ^ 2 * lorentzInner x x := by
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
    have hli_u : lorentzInner (R • x) u = R * lorentzInner x u := by
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
    unfold exactLorenzDiv
    rw [hli_s, hli_u]
    have hrt : Real.sqrt (R ^ 2 * lorentzInner x x + (R * lorentzInner x u) ^ 2) =
        R * Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) := by
      rw [show R ^ 2 * lorentzInner x x + (R * lorentzInner x u) ^ 2 =
          R ^ 2 * (lorentzInner x x + lorentzInner x u ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [hrt]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hR.ne', hsx.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < lorentzInner x x + lorentzInner x u ^ 2)).ne']
  have hscale_pd : pd j.succ (fun z => exactLorenzDiv u z 1) ![0, R, 0, 0] =
      pd j.succ (fun z => exactLorenzDiv u z 1) e1 / R ^ 3 := by
    have hRe1 : R • e1 = ![0, R, 0, 0] := by ext i; fin_cases i <;> simp [e1]
    have hU : IsOpen {z : Fin 4 → ℝ | 0 < lorentzInner z z} := isOpen_lorentzInner_gt 0
    have hev : (fun z => exactLorenzDiv u (R • z) 1) =ᶠ[𝓝 e1]
        fun z => R⁻¹ ^ 2 * exactLorenzDiv u z 1 := by
      filter_upwards [hU.mem_nhds (by change 0 < lorentzInner e1 e1; rw [he1_s]; exact zero_lt_one)]
        with z hz
      exact hhom z hz
    have hdiff_e : ∀ x : Fin 4 → ℝ, 0 < lorentzInner x x →
        DifferentiableAt ℝ (fun z => exactLorenzDiv u z 1) x := fun x hsx => by
      have hr_sq_pos : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
      have hs_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) x :=
        lorentzInner_self_contDiff.differentiable (by simp) x
      have hτ_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) x :=
        (lorentzInner_right_contDiff u).differentiable (by simp) x
      have hnum_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ => 8 * (lorentzInner z z + 2 * lorentzInner z u ^ 2)) x :=
        (hs_d.add ((hτ_d.pow 2).const_mul 2)).const_mul 8
      have hrt_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) x :=
        DifferentiableAt.comp (g := Real.sqrt)
          (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) x
          (Real.hasDerivAt_sqrt hr_sq_pos.ne').differentiableAt (hs_d.add (hτ_d.pow 2))
      have hden_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ =>
            Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z ^ 2) x :=
        hrt_d.mul (hs_d.pow 2)
      unfold exactLorenzDiv
      exact (differentiableAt_fun_div hnum_d hden_d
        (mul_ne_zero (Real.sqrt_pos.mpr hr_sq_pos).ne' (pow_ne_zero 2 hsx.ne'))).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).differentiableAt.const_mul _)
    have hsm_d : HasFDerivAt (fun z : Fin 4 → ℝ => R • z) (R • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) e1 :=
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt.const_smul R
    have hs_Re1 : 0 < lorentzInner (R • e1) (R • e1) := by
      have : lorentzInner (R • e1) (R • e1) = R ^ 2 := by
        simp [e1, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
        ring
      rw [this]; positivity
    have hcomp := (hdiff_e (R • e1) hs_Re1).hasFDerivAt.comp e1 hsm_d
    have h1 : fderiv ℝ (fun z => exactLorenzDiv u (R • z) 1) e1 (Pi.single j.succ (1 : ℝ)) =
        R * pd j.succ (fun z => exactLorenzDiv u z 1) (R • e1) := by
      change fderiv ℝ ((fun z => exactLorenzDiv u z 1) ∘ fun z => R • z) e1
          (Pi.single j.succ (1 : ℝ)) = _
      rw [hcomp.fderiv]
      simp [pd, smul_eq_mul]
    have h2 : fderiv ℝ (fun z => exactLorenzDiv u (R • z) 1) e1 (Pi.single j.succ (1 : ℝ)) =
        R⁻¹ ^ 2 * pd j.succ (fun z => exactLorenzDiv u z 1) e1 := by
      rw [hev.fderiv_eq]
      exact pd_const_mul (R⁻¹ ^ 2) (hdiff_e e1 (by rw [he1_s]; exact zero_lt_one)) j.succ
    rw [← hRe1]
    have hEq : R * pd j.succ (fun z => exactLorenzDiv u z 1) (R • e1) =
        R⁻¹ ^ 2 * pd j.succ (fun z => exactLorenzDiv u z 1) e1 := h1.symm.trans h2
    field_simp [hR.ne'] at hEq ⊢
    nlinarith [hEq]
  rw [hscale_pd, abs_div, abs_of_pos (pow_pos hR 3)]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hR 3).le
  let φ : ℝ → ℝ := fun t => exactLorenzDiv u (e1 + t • Pi.single j.succ (1 : ℝ)) 1
  have hline : HasDerivAt (fun t : ℝ => e1 + t • Pi.single j.succ (1 : ℝ))
      (Pi.single j.succ (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j.succ (1 : ℝ))).const_add e1
  have hs_t : HasDerivAt (fun t : ℝ => lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ))
      (e1 + t • Pi.single j.succ (1 : ℝ))) (if j = 0 then 2 else 0) 0 := by
    have hfun : (fun t : ℝ => lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ))
        (e1 + t • Pi.single j.succ (1 : ℝ))) =
        fun t => 1 + (if j = 0 then 2 else 0) * t + t ^ 2 := by
      funext t
      fin_cases j <;>
        simp [e1, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
          Pi.single_apply] <;> ring
    rw [hfun]
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (if j = 0 then (2 : ℝ) else 0)).const_add 1).add
      (hasDerivAt_pow 2 (0 : ℝ))
    convert h using 1
    · funext t; simp only [Pi.add_apply, id_eq]
    · ring
  have hτ_t : HasDerivAt (fun t : ℝ => lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) u)
      (u j.succ) 0 := by
    have hfun : (fun t : ℝ => lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) u) =
        fun t => u 1 + t * u j.succ := by
      funext t
      fin_cases j <;>
        simp [e1, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
          Pi.single_apply] <;> ring
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u j.succ)).const_add (u 1)
  have hx1_t : HasDerivAt (fun t : ℝ => (e1 + t • (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ)) 1)
      (if j = 0 then (1 : ℝ) else 0) 0 := by
    have hfun : (fun t : ℝ => (e1 + t • (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ)) 1) =
        fun t => 1 + (if j = 0 then (1 : ℝ) else 0) * t := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      fin_cases j <;> simp
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (if j = 0 then (1 : ℝ) else 0)).const_add 1
  have hr_sq_pos : 0 < 1 + u 1 ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (1 + u 1 ^ 2) := Real.sqrt_pos.mpr hr_sq_pos
  have he1_τ : lorentzInner e1 u = u 1 := by
    simp [e1, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hnum_t : HasDerivAt (fun t : ℝ =>
      8 * (lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) (e1 + t • Pi.single j.succ (1 : ℝ)) +
        2 * lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) u ^ 2))
      (8 * ((if j = 0 then 2 else 0) + 4 * u 1 * u j.succ)) 0 := by
    have h := (hs_t.add ((hτ_t.pow 2).const_mul 2)).const_mul 8
    convert h using 1
    simp only [zero_smul, add_zero, he1_τ]
    ring
  have hrt_t : HasDerivAt (fun t : ℝ =>
      Real.sqrt (lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) (e1 + t • Pi.single j.succ (1 : ℝ)) +
        lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) u ^ 2))
      (((if j = 0 then 2 else 0) + 2 * u 1 * u j.succ) / (2 * Real.sqrt (1 + u 1 ^ 2))) 0 := by
    have h := (hs_t.add (hτ_t.pow 2)).sqrt (by simp [he1_s, he1_τ, hr_sq_pos.ne'])
    convert h using 1
    simp only [Pi.add_apply, Pi.pow_apply, zero_smul, add_zero, he1_s, he1_τ, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
  have hs2_t : HasDerivAt (fun t : ℝ =>
      lorentzInner (e1 + t • Pi.single j.succ (1 : ℝ)) (e1 + t • Pi.single j.succ (1 : ℝ)) ^ 2)
      (2 * (if j = 0 then 2 else 0)) 0 := by
    have h := hs_t.pow 2
    convert h using 1
    simp only [zero_smul, add_zero, he1_s]
    norm_num
  have hden_t := hrt_t.mul hs2_t
  have hq_t := hnum_t.div hden_t (by simp [he1_s, he1_τ, hr_pos.ne'])
  have hφ_t : HasDerivAt φ _ 0 := hq_t.mul (hx1_t.const_mul (minkowskiMat (d := 4) 1 1))
  have hpd_eq : pd j.succ (fun z => exactLorenzDiv u z 1) e1 = deriv φ 0 := by
    have hdiff_e1 : DifferentiableAt ℝ (fun z => exactLorenzDiv u z 1) e1 := by
      have hs_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z z) e1 :=
        lorentzInner_self_contDiff.differentiable (by simp) e1
      have hτ_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => lorentzInner z u) e1 :=
        (lorentzInner_right_contDiff u).differentiable (by simp) e1
      have hnum_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ => 8 * (lorentzInner z z + 2 * lorentzInner z u ^ 2)) e1 :=
        (hs_d.add ((hτ_d.pow 2).const_mul 2)).const_mul 8
      have hrt_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ => Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2)) e1 :=
        DifferentiableAt.comp (g := Real.sqrt)
          (f := fun z : Fin 4 → ℝ => lorentzInner z z + lorentzInner z u ^ 2) e1
          (Real.hasDerivAt_sqrt (by rw [he1_s, he1_τ]; exact hr_sq_pos.ne')).differentiableAt
          (hs_d.add (hτ_d.pow 2))
      have hden_d : DifferentiableAt ℝ
          (fun z : Fin 4 → ℝ =>
            Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) * lorentzInner z z ^ 2) e1 :=
        hrt_d.mul (hs_d.pow 2)
      unfold exactLorenzDiv
      exact (differentiableAt_fun_div hnum_d hden_d
        (by rw [he1_s, he1_τ]; exact mul_ne_zero hr_pos.ne' (by norm_num))).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).differentiableAt.const_mul _)
    exact pd_eq_deriv_line hdiff_e1 j.succ
  rw [hpd_eq, hφ_t.deriv]
  simp only [Pi.mul_apply, Pi.div_apply, zero_smul, add_zero, he1_s, he1_τ, e1,
    Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiMat, Matrix.of_apply, minkowskiDiag,
    one_pow, mul_one, show (1 : Fin 4) ≠ 0 by decide, ite_true, ite_false]
  have hu1 : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u 1
  have huj : |u j.succ| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j.succ
  have hrt_ge1 : 1 ≤ Real.sqrt (1 + u 1 ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + u 1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 1)])
  have hr2 : Real.sqrt (1 + u 1 ^ 2) ^ 2 = 1 + u 1 ^ 2 := Real.sq_sqrt hr_sq_pos.le
  have habs_le : |u 1 * u j.succ| ≤ ‖u‖ ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (u 1), abs_nonneg (u j.succ)]
  have hu1_sq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← sq_abs (u 1)]; nlinarith [abs_nonneg (u 1)]
  by_cases hj : j = 0
  · subst hj
    simp only [ite_true, mul_one]
    have hrew : (8 * (2 + 4 * u 1 * u (0 : Fin 3).succ) * Real.sqrt (1 + u 1 ^ 2) -
        8 * (1 + 2 * u 1 ^ 2) *
          ((2 + 2 * u 1 * u (0 : Fin 3).succ) / (2 * Real.sqrt (1 + u 1 ^ 2)) +
            Real.sqrt (1 + u 1 ^ 2) * (2 * 2))) /
        Real.sqrt (1 + u 1 ^ 2) ^ 2 +
        8 * (1 + 2 * u 1 ^ 2) / Real.sqrt (1 + u 1 ^ 2) =
        -(16 * (1 + 2 * u 1 ^ 2)) / Real.sqrt (1 + u 1 ^ 2) := by
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      rw [hs0]
      field_simp [hr_pos.ne']
      rw [hr2]
      ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 16 * (1 + 2 * u 1 ^ 2)),
      abs_of_pos hr_pos]
    have hnum_le : 16 * (1 + 2 * u 1 ^ 2) ≤ 64 * (1 + ‖u‖) ^ 3 := by
      nlinarith [sq_nonneg (u 1), norm_nonneg u, hu1_sq]
    calc 16 * (1 + 2 * u 1 ^ 2) / Real.sqrt (1 + u 1 ^ 2)
        ≤ 64 * (1 + ‖u‖) ^ 3 / 1 := div_le_div₀ (by positivity) hnum_le zero_lt_one hrt_ge1
      _ = 64 * (1 + ‖u‖) ^ 3 := div_one _
  · simp only [hj, ite_false, zero_add, mul_zero, add_zero]
    have hrew : (8 * (4 * u 1 * u j.succ) * Real.sqrt (1 + u 1 ^ 2) -
        8 * (1 + 2 * u 1 ^ 2) * ((2 * u 1 * u j.succ) / (2 * Real.sqrt (1 + u 1 ^ 2)))) /
        Real.sqrt (1 + u 1 ^ 2) ^ 2 =
        (8 * (3 + 2 * u 1 ^ 2) * (u 1 * u j.succ)) / (Real.sqrt (1 + u 1 ^ 2) * (1 + u 1 ^ 2)) := by
      field_simp [hr_pos.ne', hr_sq_pos.ne']
      rw [hr2]
      ring
    rw [hrew, abs_div, abs_of_pos (mul_pos hr_pos hr_sq_pos)]
    have hnum_le : |8 * (3 + 2 * u 1 ^ 2) * (u 1 * u j.succ)| ≤
        64 * (1 + ‖u‖) ^ 3 * (1 + u 1 ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * (3 + 2 * u 1 ^ 2))]
      have h1 : 8 * (3 + 2 * u 1 ^ 2) ≤ 24 * (1 + u 1 ^ 2) := by linarith [sq_nonneg (u 1)]
      have h2 : |u 1 * u j.succ| ≤ (1 + ‖u‖) ^ 3 := by
        have h3 : ‖u‖ ^ 2 ≤ (1 + ‖u‖) ^ 3 := by nlinarith [norm_nonneg u]
        linarith [habs_le]
      nlinarith [abs_nonneg (u 1 * u j.succ), sq_nonneg (u 1), norm_nonneg u]
    calc |8 * (3 + 2 * u 1 ^ 2) * (u 1 * u j.succ)| / (Real.sqrt (1 + u 1 ^ 2) * (1 + u 1 ^ 2))
        ≤ 64 * (1 + ‖u‖) ^ 3 * (1 + u 1 ^ 2) / (1 * (1 + u 1 ^ 2)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity)
            (mul_le_mul_of_nonneg_right hrt_ge1 hr_sq_pos.le)
      _ = 64 * (1 + ‖u‖) ^ 3 := by field_simp [hr_sq_pos.ne']

private theorem modeVelocity4_lorentzInner (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) :
    lorentzInner (modeVelocity4 m hm p) (modeVelocity4 m hm p) = -1 := by
  have hsq : onShellEnergy m hm p ^ 2 = ‖p‖ ^ 2 + m ^ 2 := onShellEnergy_sq m hm p
  have hp : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [modeVelocity4, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec,
    Matrix.diagonal_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num
  field_simp [hm.ne']
  nlinarith [hsq, hp]

private theorem smoothUnitMassGauge_eq_raw_near (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x)
    (a : Fin 4) :
    (fun z => smoothUnitMassGauge u z a) =ᶠ[𝓝 x] fun z => rawUnitMassGauge u z a := by
  filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
  unfold smoothUnitMassGauge
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem lorenzDiv_pureGauge_smoothUnitMassGauge_near
    (u : Fin 4 → ℝ) (hu : lorentzInner u u = -1) (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x)
    (d : Fin 4) :
    lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) d x =
      exactLorenzDiv u x d := by
  have hpg_ev : LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) =ᶠ[𝓝 x]
      LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u) := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
    ext a b
    unfold LinearizedAreaIdentity.pureGauge pd
    simp only [Matrix.of_apply]
    rw [(smoothUnitMassGauge_eq_raw_near u z hz b).fderiv_eq,
      (smoothUnitMassGauge_eq_raw_near u z hz a).fderiv_eq]
  have htr_ev : ∀ a : Fin 4,
      (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) y a d) =ᶠ[𝓝 x]
        fun y => traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) y a d := by
    intro a
    filter_upwards [hpg_ev] with y hy
    unfold traceReversed metricTraceFlat
    rw [hy]
  unfold lorenzDiv
  have hpd_eq : ∀ a ρ : Fin 4,
      pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) y a d) x =
        pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u)) y a d) x := by
    intro a ρ
    unfold pd
    rw [(htr_ev a).fderiv_eq]
  simp_rw [hpd_eq]
  exact lorenzDiv_pureGauge_rawUnitMassGauge u hu x (by linarith) d

private theorem lorenzDiv_pureGauge_smoothDipoleGauge_near
    (u : Fin 4 → ℝ) (hu : lorentzInner u u = -1) (c : Fin 4) (x : Fin 4 → ℝ)
    (hx : 2 < lorentzInner x x) (d : Fin 4) :
    lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c)) d x =
      pd c (fun z => exactLorenzDiv u z d) x := by
  have hsm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun z => smoothUnitMassGauge u z a) := fun a =>
    contDiff_slice_of_temperate (smoothUnitMassGauge_pair_hasTemperateGrowth a) u
  have hpd_comm : ∀ (φ : (Fin 4 → ℝ) → ℝ), ContDiff ℝ ∞ φ → ∀ i k : Fin 4,
      pd i (pd k φ) = pd k (pd i φ) := fun φ hφ i k =>
    funext fun z => pd_comm isOpen_univ hφ.contDiffOn (mem_univ z) i k
  have hpg_eq : ∀ (z : Fin 4 → ℝ) (a b : Fin 4),
      LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c) z a b =
        pd c (fun w => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w a b) z := by
    intro z a b
    unfold LinearizedAreaIdentity.pureGauge smoothDipoleGauge
    simp only [Matrix.of_apply]
    have h1 : pd a (pd c (fun w => smoothUnitMassGauge u w b)) z =
        pd c (pd a (fun w => smoothUnitMassGauge u w b)) z := by
      rw [hpd_comm _ (hsm b) a c]
    have h2 : pd b (pd c (fun w => smoothUnitMassGauge u w a)) z =
        pd c (pd b (fun w => smoothUnitMassGauge u w a)) z := by
      rw [hpd_comm _ (hsm a) b c]
    rw [h1, h2, ← pd_add
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hsm b).contDiffOn a) (mem_univ z))
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hsm a).contDiffOn b) (mem_univ z))]
  have hpg_sm : Smooth Set.univ (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) :=
    smooth_pureGauge hsm
  have htr_eq : ∀ a : Fin 4,
      (fun w => traceReversed (LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c)) w a d) =
        pd c (fun w => traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d) := by
    intro a
    funext z
    unfold traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have htr_d : ∀ i j : Fin 4, DifferentiableAt ℝ
        (fun w => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z := fun i j =>
      hpg_sm.apply_differentiableAt isOpen_univ (mem_univ z) i j
    have hsum_eq : ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
        LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c) z i j =
        pd c (fun w => ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
          LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z := by
      have h1 : ∀ i j : Fin 4, minkowskiMat (d := 4) i j *
          LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c) z i j =
          pd c (fun w => minkowskiMat (d := 4) i j *
            LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z := fun i j => by
        rw [hpg_eq z i j, ← pd_const_mul _ (htr_d i j) c]
      simp_rw [h1]
      have h2 : ∀ i : Fin 4, ∑ j : Fin 4,
          pd c (fun w => minkowskiMat (d := 4) i j *
            LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z =
          pd c (fun w => ∑ j : Fin 4, minkowskiMat (d := 4) i j *
            LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z := fun i =>
        (pd_sum Finset.univ (fun j _ => (htr_d i j).const_mul _) c).symm
      simp_rw [h2]
      exact (pd_sum Finset.univ
        (fun i _ => DifferentiableAt.fun_sum fun j _ => (htr_d i j).const_mul _) c).symm
    rw [hpg_eq z a d, hsum_eq]
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
        LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) z :=
      DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (htr_d i j).const_mul _
    have hsc := pd_const_mul ((1 / 2 : ℝ) * minkowskiMat (d := 4) a d) hsum_d c
    have hsub := pd_sub (htr_d a d) (hsum_d.const_mul ((1 / 2 : ℝ) * minkowskiMat (d := 4) a d)) c
    have hrew : (fun w => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w a d -
        1 / 2 * (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
          LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) *
          minkowskiMat (d := 4) a d) =
        fun w => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w a d -
          (1 / 2 * minkowskiMat (d := 4) a d) *
            (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
              LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) w i j) := by
      funext w; ring
    rw [hrew, hsub, hsc]
    ring
  have htr_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun w =>
      traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d) := by
    intro a
    unfold traceReversed metricTraceFlat
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_univ.mp (hpg_sm a d)).sub
      ((contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        contDiff_const.mul (contDiffOn_univ.mp (hpg_sm i j)))).mul contDiff_const)
  have hld_comm : lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c)) d x =
      pd c (fun z => lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) d z) x := by
    unfold lorenzDiv
    simp_rw [htr_eq]
    have hswap : ∀ a ρ : Fin 4,
        pd ρ (pd c (fun w =>
          traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d)) x =
        pd c (pd ρ (fun w =>
          traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d)) x :=
      fun a ρ => by rw [hpd_comm _ (htr_sm a) ρ c]
    simp_rw [hswap]
    have hd_all : ∀ a ρ : Fin 4, DifferentiableAt ℝ (pd ρ (fun w =>
        traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d)) x :=
      fun a ρ => differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (htr_sm a).contDiffOn ρ) (mem_univ x)
    have h1 : ∀ a ρ : Fin 4, minkowskiMat (d := 4) a ρ * pd c (pd ρ (fun w =>
        traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) w a d)) x =
        pd c (fun w => minkowskiMat (d := 4) a ρ * pd ρ (fun y =>
          traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) y a d) w) x :=
      fun a ρ => (pd_const_mul (minkowskiMat (d := 4) a ρ) (hd_all a ρ) c).symm
    simp_rw [h1]
    have h2 : ∀ a : Fin 4, ∑ ρ : Fin 4, pd c (fun w => minkowskiMat (d := 4) a ρ * pd ρ (fun y =>
        traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) y a d) w) x =
        pd c (fun w => ∑ ρ : Fin 4, minkowskiMat (d := 4) a ρ * pd ρ (fun y =>
          traceReversed (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) y a d) w) x :=
      fun a => (pd_sum Finset.univ (fun ρ _ => (hd_all a ρ).const_mul _) c).symm
    simp_rw [h2]
    exact (pd_sum Finset.univ
      (fun a _ => DifferentiableAt.fun_sum fun ρ _ => (hd_all a ρ).const_mul _) c).symm
  rw [hld_comm]
  have hev : (fun z => lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u)) d z) =ᶠ[𝓝 x]
      fun z => exactLorenzDiv u z d := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
    exact lorenzDiv_pureGauge_smoothUnitMassGauge_near u hu z hz d
  unfold pd
  rw [hev.fderiv_eq]

private theorem lorenzDiv_pureGauge_convergentAreaGauge_eq
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (d : Fin 4) (x : Fin 4 → ℝ) :
    lorenzDiv (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) d x =
      (∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p *
          lorenzDiv (LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge (modeVelocity4 m hm p))) d x
        ∂(massShellMeasure m hm)) +
      ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p *
          lorenzDiv (LinearizedAreaIdentity.pureGauge
            (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) d x
        ∂(massShellMeasure m hm) := by
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let g := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑g :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp g.continuous).mul
        ((g.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  have hsingle : ∀ {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
      (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |w p| ≤ C)
      {K : Fin 4 → (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
      (hK : ∀ a : Fin 4, Function.HasTemperateGrowth (K a)),
      let ξ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z a =>
        ∫ p : PauliJordan.Momentum, w p * K a (modeVelocity4 m hm p, z) ∂(massShellMeasure m hm)
      lorenzDiv (LinearizedAreaIdentity.pureGauge ξ) d x =
        ∫ p : PauliJordan.Momentum, w p *
          lorenzDiv (LinearizedAreaIdentity.pureGauge (fun z a => K a (modeVelocity4 m hm p, z))) d x
          ∂(massShellMeasure m hm) := by
    intro w hw_cont hw_dec K hK ξ
    have hK_pd : ∀ (c a : Fin 4), Function.HasTemperateGrowth
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pd c (fun z => K a (p.1, z)) p.2) := fun c a => by
      have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pd c (fun z => K a (p.1, z)) p.2) =
          fun p => fderiv ℝ (K a) p (0, Pi.single c (1 : ℝ)) := by
        funext p
        have hcomp := ((hK a).1.differentiable (by simp) p).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
        change HasFDerivAt (fun z => K a (p.1, z)) _ p.2 at hcomp
        unfold pd; rw [hcomp.fderiv]; rfl
      rw [heq]
      exact hasTemperateGrowth_fderiv_apply (hK a) (0, Pi.single c (1 : ℝ))
    have hpg_tg : ∀ a b : Fin 4, Function.HasTemperateGrowth
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          LinearizedAreaIdentity.pureGauge (fun z c => K c (p.1, z)) p.2 a b) := fun a b =>
      (hK_pd a b).add (hK_pd b a)
    have htr_tg : ∀ a b : Fin 4, Function.HasTemperateGrowth
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          traceReversed (LinearizedAreaIdentity.pureGauge (fun z c => K c (p.1, z))) p.2 a b) := by
      intro a b
      unfold traceReversed metricTraceFlat
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (hpg_tg a b).sub
        ((((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul (Function.HasTemperateGrowth.sum fun i _ =>
          Function.HasTemperateGrowth.sum fun j _ =>
            (Function.HasTemperateGrowth.const (minkowskiMat (d := 4) i j)).mul
              (hpg_tg i j))).mul (Function.HasTemperateGrowth.const _)))
    have hpd_tr_tg : ∀ a ρ : Fin 4, Function.HasTemperateGrowth
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (p.1, z))) y a d) p.2) := fun a ρ => by
      have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (p.1, z))) y a d) p.2) =
          fun p => fderiv ℝ (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
            traceReversed (LinearizedAreaIdentity.pureGauge (fun z c => K c (q.1, z))) q.2 a d) p
            (0, Pi.single ρ (1 : ℝ)) := by
        funext p
        have hcomp := ((htr_tg a d).1.differentiable (by simp) p).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
        change HasFDerivAt (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
          (fun z c => K c (p.1, z))) y a d) _ p.2 at hcomp
        unfold pd; rw [hcomp.fderiv]; rfl
      rw [heq]
      exact hasTemperateGrowth_fderiv_apply (htr_tg a d) (0, Pi.single ρ (1 : ℝ))
    have hint_of_tg : ∀ {H : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ},
        Function.HasTemperateGrowth H → ∀ y : Fin 4 → ℝ,
        Integrable (fun p => w p * H (modeVelocity4 m hm p, y)) (massShellMeasure m hm) :=
      fun hH y => integrable_weight_mul_temperate m hm hw_cont hw_dec hH y
    have hpg_int_eq : ∀ a b : Fin 4, ∀ y : Fin 4 → ℝ,
        LinearizedAreaIdentity.pureGauge ξ y a b =
          ∫ p : PauliJordan.Momentum, w p *
            LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y a b
            ∂(massShellMeasure m hm) := fun a b y => by
      unfold LinearizedAreaIdentity.pureGauge
      simp only [Matrix.of_apply, mul_add]
      rw [(contDiff_and_pd_parametric_integral m hm hw_cont hw_dec (hK b)).2 a y,
        (contDiff_and_pd_parametric_integral m hm hw_cont hw_dec (hK a)).2 b y,
        ← integral_add (hint_of_tg (hK_pd a b) y) (hint_of_tg (hK_pd b a) y)]
    have htr_int_eq : ∀ a : Fin 4,
        (fun y => traceReversed (LinearizedAreaIdentity.pureGauge ξ) y a d) =
          fun y => ∫ p : PauliJordan.Momentum, w p *
            traceReversed (LinearizedAreaIdentity.pureGauge
              (fun z c => K c (modeVelocity4 m hm p, z))) y a d
            ∂(massShellMeasure m hm) := fun a => by
      funext y
      unfold traceReversed metricTraceFlat
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hpg_int_eq]
      have h1 : (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
            ∫ p : PauliJordan.Momentum, w p *
              LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j
              ∂(massShellMeasure m hm)) =
          ∫ p : PauliJordan.Momentum, w p *
            (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
              LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j)
            ∂(massShellMeasure m hm) := by
        have hsum_j : ∀ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
              ∫ p : PauliJordan.Momentum, w p *
                LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j
                ∂(massShellMeasure m hm) =
            ∫ p : PauliJordan.Momentum, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
              (w p * LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j)
              ∂(massShellMeasure m hm) := fun i => by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum Finset.univ fun j _ =>
            (hint_of_tg (hpg_tg i j) y).const_mul (minkowskiMat (d := 4) i j)).symm
        simp_rw [hsum_j]
        rw [← integral_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ =>
            (hint_of_tg (hpg_tg i j) y).const_mul (minkowskiMat (d := 4) i j)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ← integral_const_mul, ← integral_mul_const]
      have hint_sum : Integrable (fun p : PauliJordan.Momentum =>
          1 / 2 * (w p * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
            LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j) *
            minkowskiMat (d := 4) a d) (massShellMeasure m hm) := by
        have heq : (fun p : PauliJordan.Momentum =>
            1 / 2 * (w p * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat (d := 4) i j *
              LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j) *
              minkowskiMat (d := 4) a d) =
            fun p => (1 / 2 * minkowskiMat (d := 4) a d) * ∑ i : Fin 4, ∑ j : Fin 4,
              minkowskiMat (d := 4) i j * (w p *
                LinearizedAreaIdentity.pureGauge (fun z c => K c (modeVelocity4 m hm p, z)) y i j) := by
          funext p
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact (integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ =>
            (hint_of_tg (hpg_tg i j) y).const_mul _).const_mul _
      rw [← integral_sub (hint_of_tg (hpg_tg a d) y) hint_sum]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => by ring)
    unfold lorenzDiv
    simp_rw [htr_int_eq]
    have hpd_each : ∀ a ρ : Fin 4,
        pd ρ (fun y => ∫ p : PauliJordan.Momentum, w p *
          traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (modeVelocity4 m hm p, z))) y a d
          ∂(massShellMeasure m hm)) x =
        ∫ p : PauliJordan.Momentum, w p *
          pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (modeVelocity4 m hm p, z))) y a d) x
          ∂(massShellMeasure m hm) := fun a ρ =>
      (contDiff_and_pd_parametric_integral m hm hw_cont hw_dec (htr_tg a d)).2 ρ x
    simp_rw [hpd_each]
    have hsum_ρ : ∀ a : Fin 4, ∑ ρ : Fin 4, minkowskiMat (d := 4) a ρ *
        ∫ p : PauliJordan.Momentum, w p *
          pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (modeVelocity4 m hm p, z))) y a d) x
          ∂(massShellMeasure m hm) =
        ∫ p : PauliJordan.Momentum, ∑ ρ : Fin 4, minkowskiMat (d := 4) a ρ *
          (w p * pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
            (fun z c => K c (modeVelocity4 m hm p, z))) y a d) x)
          ∂(massShellMeasure m hm) := fun a => by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun ρ _ =>
        (hint_of_tg (hpd_tr_tg a ρ) x).const_mul (minkowskiMat (d := 4) a ρ)).symm
    simp_rw [hsum_ρ]
    rw [← integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun ρ _ =>
        (hint_of_tg (hpd_tr_tg a ρ) x).const_mul (minkowskiMat (d := 4) a ρ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  let ξM : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z a =>
    ∫ p : PauliJordan.Momentum,
      monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) z a
      ∂(massShellMeasure m hm)
  let ξD : Fin 3 → (Fin 4 → ℝ) → Fin 4 → ℝ := fun j z a =>
    ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ z a
      ∂(massShellMeasure m hm)
  have hξM_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun z => ξM z a) := fun a =>
    (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
      (smoothUnitMassGauge_pair_hasTemperateGrowth a)).1
  have hξD_sm : ∀ (j : Fin 3) (a : Fin 4), ContDiff ℝ ∞ (fun z => ξD j z a) := fun j a =>
    (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a)).1
  have hsplit : convergentAreaGauge m hm G f =
      fun z a => ξM z a + ∑ j : Fin 3, ξD j z a := by
    funext z a
    exact convergentAreaGauge_eq_sum_integrals m hm G f z a
  have hld_add : ∀ {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ},
      Smooth Set.univ h₁ → Smooth Set.univ h₂ →
      lorenzDiv (fun y => h₁ y + h₂ y) d x = lorenzDiv h₁ d x + lorenzDiv h₂ d x := by
    intro h₁ h₂ hh₁ hh₂
    have htr_add : ∀ a : Fin 4,
        (fun y => traceReversed (fun w => h₁ w + h₂ w) y a d) =
          fun y => traceReversed h₁ y a d + traceReversed h₂ y a d := fun a => by
      funext y
      unfold traceReversed metricTraceFlat
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    have htr_d : ∀ {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}, Smooth Set.univ h →
        ∀ a : Fin 4, DifferentiableAt ℝ (fun y => traceReversed h y a d) x := fun hh a => by
      unfold traceReversed metricTraceFlat
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (hh.apply_differentiableAt isOpen_univ (mem_univ x) a d).sub
        ((((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun i _ =>
          DifferentiableAt.fun_sum fun j _ =>
            (differentiableAt_const _).mul (hh.apply_differentiableAt isOpen_univ
              (mem_univ x) i j)))).mul (differentiableAt_const _))
    unfold lorenzDiv
    simp_rw [htr_add]
    have hpd : ∀ a ρ : Fin 4, pd ρ (fun y => traceReversed h₁ y a d + traceReversed h₂ y a d) x =
        pd ρ (fun y => traceReversed h₁ y a d) x + pd ρ (fun y => traceReversed h₂ y a d) x :=
      fun a ρ => pd_add (htr_d hh₁ a) (htr_d hh₂ a) ρ
    simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hpg_split : LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) =
      fun z => LinearizedAreaIdentity.pureGauge ξM z +
        (LinearizedAreaIdentity.pureGauge (ξD 0) z +
          (LinearizedAreaIdentity.pureGauge (ξD 1) z +
            LinearizedAreaIdentity.pureGauge (ξD 2) z)) := by
    funext z; ext a b
    rw [hsplit]
    unfold LinearizedAreaIdentity.pureGauge
    simp only [Matrix.of_apply, Matrix.add_apply, Fin.sum_univ_three]
    have dM := fun c => (hξM_sm c).differentiable (by simp) z
    have d0 := fun c => (hξD_sm 0 c).differentiable (by simp) z
    have d1 := fun c => (hξD_sm 1 c).differentiable (by simp) z
    have d2 := fun c => (hξD_sm 2 c).differentiable (by simp) z
    have hpa : ∀ (φ ψ : (Fin 4 → ℝ) → ℝ), DifferentiableAt ℝ φ z → DifferentiableAt ℝ ψ z →
        ∀ c, pd c (fun y => φ y + ψ y) z = pd c φ z + pd c ψ z := fun φ ψ hφ hψ c =>
      pd_add hφ hψ c
    have d01 : ∀ c, DifferentiableAt ℝ (fun y => ξD 0 y c + ξD 1 y c) z := fun c =>
      (d0 c).add (d1 c)
    have d012 : ∀ c, DifferentiableAt ℝ (fun y => ξD 0 y c + ξD 1 y c + ξD 2 y c) z := fun c =>
      (d01 c).add (d2 c)
    rw [hpa _ _ (dM b) (d012 b) a, hpa _ _ (d01 b) (d2 b) a, hpa _ _ (d0 b) (d1 b) a,
      hpa _ _ (dM a) (d012 a) b, hpa _ _ (d01 a) (d2 a) b, hpa _ _ (d0 a) (d1 a) b]
    ring
  rw [hpg_split,
    hld_add (smooth_pureGauge hξM_sm)
      ((smooth_pureGauge (hξD_sm 0)).add ((smooth_pureGauge (hξD_sm 1)).add
        (smooth_pureGauge (hξD_sm 2)))),
    hld_add (smooth_pureGauge (hξD_sm 0))
      ((smooth_pureGauge (hξD_sm 1)).add (smooth_pureGauge (hξD_sm 2))),
    hld_add (smooth_pureGauge (hξD_sm 1)) (smooth_pureGauge (hξD_sm 2)),
    Fin.sum_univ_three]
  rw [hsingle hm_cont hm_dec (K := fun a p => smoothUnitMassGauge p.1 p.2 a)
      smoothUnitMassGauge_pair_hasTemperateGrowth,
    hsingle (hd_cont 0) (hd_dec 0) (K := fun a p => smoothDipoleGauge p.1 (0 : Fin 3).succ p.2 a)
      (smoothDipoleGauge_pair_hasTemperateGrowth (0 : Fin 3).succ),
    hsingle (hd_cont 1) (hd_dec 1) (K := fun a p => smoothDipoleGauge p.1 (1 : Fin 3).succ p.2 a)
      (smoothDipoleGauge_pair_hasTemperateGrowth (1 : Fin 3).succ),
    hsingle (hd_cont 2) (hd_dec 2) (K := fun a p => smoothDipoleGauge p.1 (2 : Fin 3).succ p.2 a)
      (smoothDipoleGauge_pair_hasTemperateGrowth (2 : Fin 3).succ)]
  ring

end PrivateGaugeSmoothnessAndAlgebra

section PrivateScalingAndExactBounds

private theorem minkowskiMat_eq_minkowskiMetric' :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMat, minkowskiDiag, minkowskiMetric]

private theorem lorentz_transpose_mul_minkowskiMat_mul' (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * minkowskiMat * Λ.val = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric']
  exact Λ.property.1

private theorem lorentz_mul_inv' (Λ : RestrictedLorentzGroup) :
    Λ.val * (Λ⁻¹).val = 1 := by
  rw [← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val]

private theorem lorentz_inv_mul' (Λ : RestrictedLorentzGroup) :
    (Λ⁻¹).val * Λ.val = 1 := by
  rw [← RestrictedLorentzGroup.mul_val, inv_mul_cancel, RestrictedLorentzGroup.one_val]

private theorem lorentzInner_lorentz_mulVec (Λ : RestrictedLorentzGroup) (u v : Fin 4 → ℝ) :
    lorentzInner (Λ.val *ᵥ u) (Λ.val *ᵥ v) = lorentzInner u v := by
  unfold lorentzInner
  rw [dotProduct_comm, dotProduct_comm (minkowskiMetric *ᵥ u) v]
  exact MassShellLorentz.preserves_metric_pair Λ v u

private theorem lorentzInner_lorentz_inv_mulVec (Λ : RestrictedLorentzGroup) (u v : Fin 4 → ℝ) :
    lorentzInner ((Λ⁻¹).val *ᵥ u) ((Λ⁻¹).val *ᵥ v) = lorentzInner u v :=
  lorentzInner_lorentz_mulVec Λ⁻¹ u v

private theorem lorentzInner_smul_left (t : ℝ) (u v : Fin 4 → ℝ) :
    lorentzInner (t • u) v = t * lorentzInner u v := by
  simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  norm_num; ring

private theorem lorentzInner_smul_self (t : ℝ) (x : Fin 4 → ℝ) :
    lorentzInner (t • x) (t • x) = t ^ 2 * lorentzInner x x := by
  simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  norm_num; ring

private theorem hasTemperateGrowth_pd_pair {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ}
    (hK : Function.HasTemperateGrowth K) (c : Fin 4) :
    Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pd c (fun z => K (p.1, z)) p.2) := by
  have heq : (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => pd c (fun z => K (p.1, z)) p.2) =
      fun p => fderiv ℝ K p (0, Pi.single c (1 : ℝ)) := by
    funext p
    have hdiff : DifferentiableAt ℝ K p := hK.1.differentiable (by simp) p
    have hcomp := hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_pair_inr p.1 p.2)
    change HasFDerivAt (fun z : Fin 4 → ℝ => K (p.1, z)) _ p.2 at hcomp
    unfold pd
    rw [hcomp.fderiv]
    rfl
  rw [heq]
  exact hasTemperateGrowth_fderiv_apply hK (0, Pi.single c (1 : ℝ))

private theorem pd_hom_inv_pow {φ : (Fin 4 → ℝ) → ℝ} {d : ℕ} {t : ℝ} {z : Fin 4 → ℝ}
    (ht : 0 < t) (hφ : ContDiff ℝ ∞ φ)
    (hhom : (fun w => φ (t • w)) =ᶠ[𝓝 z] fun w => t⁻¹ ^ d * φ w) (c : Fin 4) :
    pd c φ (t • z) = t⁻¹ ^ (d + 1) * pd c φ z := by
  have hd1 : DifferentiableAt ℝ φ (t • z) := hφ.differentiable (by simp) (t • z)
  have hd2 : DifferentiableAt ℝ φ z := hφ.differentiable (by simp) z
  have hscale : HasFDerivAt (fun w : Fin 4 → ℝ => t • w)
      (t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) z :=
    (t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt
  have hL : HasFDerivAt (fun w => φ (t • w))
      ((fderiv ℝ φ (t • z)).comp (t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ))) z :=
    hd1.hasFDerivAt.comp z hscale
  have hR : HasFDerivAt (fun w => t⁻¹ ^ d * φ w) ((t⁻¹ ^ d) • fderiv ℝ φ z) z :=
    hd2.hasFDerivAt.const_mul (t⁻¹ ^ d)
  have heq : (fderiv ℝ φ (t • z)).comp (t • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) =
      (t⁻¹ ^ d) • fderiv ℝ φ z := by
    rw [← hL.fderiv, hhom.fderiv_eq, hR.fderiv]
  have happ := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single c (1 : ℝ))) heq
  change fderiv ℝ φ (t • z) (t • Pi.single c (1 : ℝ)) =
    t⁻¹ ^ d * fderiv ℝ φ z (Pi.single c (1 : ℝ)) at happ
  rw [map_smul, smul_eq_mul] at happ
  change t * pd c φ (t • z) = t⁻¹ ^ d * pd c φ z at happ
  calc pd c φ (t • z) = t⁻¹ * (t * pd c φ (t • z)) := by field_simp [ht.ne']
    _ = t⁻¹ * (t⁻¹ ^ d * pd c φ z) := by rw [happ]
    _ = t⁻¹ ^ (d + 1) * pd c φ z := by rw [pow_succ]; ring

private theorem hom_inv_pow_pd {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z)) (c : Fin 4) :
    ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      pd c (fun w => K (u, w)) (t • z) = t⁻¹ ^ (d + 1) * pd c (fun w => K (u, w)) z := by
  intro u z t hz ht
  have hev : (fun w => K (u, t • w)) =ᶠ[𝓝 z] fun w => t⁻¹ ^ d * K (u, w) := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hz] with w hw
    exact hhom u w t hw ht
  exact pd_hom_inv_pow (by linarith) (contDiff_slice_of_temperate hK u) hev c

private theorem poincareEdgeParam_lorentzInner_lower (g : PoincareCover) (s₀ : ℝ) :
    ∃ (R₀ C₁ : ℝ), 4 ≤ R₀ ∧ 1 ≤ C₁ ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      ‖LinearizedAreaIdentity.poincareEdgeParam g s y‖ ≤ C₁ * (1 + ‖y‖) ∧
      (R₀ ≤ ‖y‖ →
        (1 / 2) * ‖y‖ ^ 2 ≤ lorentzInner
            (LinearizedAreaIdentity.poincareEdgeParam g s y)
            (LinearizedAreaIdentity.poincareEdgeParam g s y) ∧
        8 < lorentzInner
            (LinearizedAreaIdentity.poincareEdgeParam g s y)
            (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
  let Λ := sl2c_to_lorentz g.2
  let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
  let KΛ : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |Λ.val i j|
  have hKΛ_nn : 0 ≤ KΛ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C₁ : ℝ := 1 + KΛ * (|s₀| + 2) + ‖g.1‖
  let R₀ : ℝ := max 5 (8 * (|b 2| + |b 3|) + 2 * (|s₀| + 1 + |b 0|) + 4)
  refine ⟨R₀, C₁, le_trans (by norm_num) (le_max_left _ _),
    by dsimp only [C₁]; linarith [mul_nonneg hKΛ_nn (by positivity : 0 ≤ |s₀| + 2),
      norm_nonneg g.1], fun s hs y => ⟨?_, fun hy => ?_⟩⟩
  · have hs_abs : |s| ≤ |s₀| + 1 := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le s₀],
      by linarith [hs.2, le_abs_self s₀]⟩
    have hstd : ‖LinearizedAreaIdentity.stdEdgeParam s y‖ ≤ |s₀| + 1 + ‖y‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      fin_cases i
      · change |s| ≤ _; linarith [norm_nonneg y]
      · change |s| ≤ _; linarith [norm_nonneg y]
      · have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
        change |y 0| ≤ _; linarith [abs_nonneg s₀]
      · have h1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
        change |y 1| ≤ _; linarith [abs_nonneg s₀]
    let v : Fin 4 → ℝ := LinearizedAreaIdentity.stdEdgeParam s y
    have hLv : ‖Λ.val *ᵥ v‖ ≤ KΛ * ‖v‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKΛ_nn (norm_nonneg v))).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      have hrow : ∑ j : Fin 4, |Λ.val i j| ≤ KΛ :=
        Finset.single_le_sum (f := fun i' => ∑ j : Fin 4, |Λ.val i' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      calc |(Λ.val *ᵥ v) i| = |∑ j : Fin 4, Λ.val i j * v j| := rfl
        _ ≤ ∑ j : Fin 4, |Λ.val i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 4, |Λ.val i j| * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
        _ = (∑ j : Fin 4, |Λ.val i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ KΛ * ‖v‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg v)
    change ‖Λ.val *ᵥ v + g.1‖ ≤ C₁ * (1 + ‖y‖)
    calc ‖Λ.val *ᵥ v + g.1‖ ≤ ‖Λ.val *ᵥ v‖ + ‖g.1‖ := norm_add_le _ _
      _ ≤ KΛ * ‖v‖ + ‖g.1‖ := add_le_add hLv le_rfl
      _ ≤ KΛ * (|s₀| + 1 + ‖y‖) + ‖g.1‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hstd hKΛ_nn) le_rfl
      _ ≤ C₁ * (1 + ‖y‖) := by
          have h1 : KΛ * (|s₀| + 1 + ‖y‖) ≤ KΛ * (|s₀| + 2) * (1 + ‖y‖) := by
            have h2 : |s₀| + 1 + ‖y‖ ≤ (|s₀| + 2) * (1 + ‖y‖) := by
              nlinarith [abs_nonneg s₀, norm_nonneg y]
            have := mul_le_mul_of_nonneg_left h2 hKΛ_nn
            linarith
          have h3 : ‖g.1‖ ≤ ‖g.1‖ * (1 + ‖y‖) := by nlinarith [norm_nonneg g.1, norm_nonneg y]
          have h4 : (0 : ℝ) ≤ 1 * (1 + ‖y‖) := by positivity
          dsimp only [C₁]; linarith
  · have hinv : (Λ⁻¹).val *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y =
        LinearizedAreaIdentity.stdEdgeParam s y + b := by
      unfold LinearizedAreaIdentity.poincareEdgeParam lorentzAction
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lorentz_inv_mul' Λ, Matrix.one_mulVec]
    have hli : lorentzInner (LinearizedAreaIdentity.poincareEdgeParam g s y)
        (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        -((s + b 0) ^ 2) + (s + b 1) ^ 2 + (y 0 + b 2) ^ 2 + (y 1 + b 3) ^ 2 := by
      rw [← lorentzInner_lorentz_inv_mulVec Λ, hinv]
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.add_apply, LinearizedAreaIdentity.stdEdgeParam,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    have hs_abs : |s| ≤ |s₀| + 1 := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le s₀],
      by linarith [hs.2, le_abs_self s₀]⟩
    have hsb0 : |s + b 0| ≤ |s₀| + 1 + |b 0| :=
      (abs_add_le s (b 0)).trans (by linarith)
    have hsb0_sq : (s + b 0) ^ 2 ≤ (|s₀| + 1 + |b 0|) ^ 2 := by
      rw [← sq_abs (s + b 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsb0 2
    have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
    have hyn_sq : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      have hmax : ‖y‖ ≤ max |y 0| |y 1| :=
        (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i => by
          fin_cases i
          · simpa [Real.norm_eq_abs] using le_max_left |y 0| |y 1|
          · simpa [Real.norm_eq_abs] using le_max_right |y 0| |y 1|
      have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) hmax 2
      rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 1)]
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 0)]
    have hy5 : 5 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
    have hy_lin : 8 * (|b 2| + |b 3|) + 2 * (|s₀| + 1 + |b 0|) + 4 ≤ ‖y‖ :=
      le_trans (le_max_right _ _) hy
    have hcross : -(2 * |b 2| * ‖y‖) ≤ 2 * y 0 * b 2 ∧ -(2 * |b 3| * ‖y‖) ≤ 2 * y 1 * b 3 := by
      constructor
      · have h1 : |2 * y 0 * b 2| ≤ 2 * |b 2| * ‖y‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := mul_le_mul_of_nonneg_left hy0 (by positivity : (0 : ℝ) ≤ 2 * |b 2|)
          linarith
        linarith [(abs_le.mp h1).1]
      · have h1 : |2 * y 1 * b 3| ≤ 2 * |b 3| * ‖y‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 2 * |b 3|)
          linarith
        linarith [(abs_le.mp h1).1]
    have hlow : (1 / 2) * ‖y‖ ^ 2 ≤ lorentzInner
        (LinearizedAreaIdentity.poincareEdgeParam g s y)
        (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      rw [hli]
      have hA : (|s₀| + 1 + |b 0|) ^ 2 ≤ (1 / 4) * ‖y‖ ^ 2 := by
        have h1 : 2 * (|s₀| + 1 + |b 0|) ≤ ‖y‖ := by
          linarith [abs_nonneg (b 2), abs_nonneg (b 3)]
        have h2 : (2 * (|s₀| + 1 + |b 0|)) ^ 2 ≤ ‖y‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        linarith
      have hB : 2 * (|b 2| + |b 3|) * ‖y‖ ≤ (1 / 4) * ‖y‖ ^ 2 := by
        have h1 : 8 * (|b 2| + |b 3|) ≤ ‖y‖ := by
          linarith [abs_nonneg s₀, abs_nonneg (b 0)]
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
        linarith
      have hexp : -((s + b 0) ^ 2) + (s + b 1) ^ 2 + (y 0 + b 2) ^ 2 + (y 1 + b 3) ^ 2 =
          -((s + b 0) ^ 2) + (s + b 1) ^ 2 + (y 0 ^ 2 + y 1 ^ 2) +
            (2 * y 0 * b 2 + 2 * y 1 * b 3) + (b 2 ^ 2 + b 3 ^ 2) := by ring
      rw [hexp]
      linarith [sq_nonneg (s + b 1), sq_nonneg (b 2), sq_nonneg (b 3),
        hsb0_sq, hyn_sq, hA, hB, hcross.1, hcross.2]
    have hgt8 : 8 < (1 / 2) * ‖y‖ ^ 2 := by
      have h25 : (25 : ℝ) ≤ ‖y‖ ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hy5 2
        linarith
      linarith
    exact ⟨hlow, lt_of_lt_of_le hgt8 hlow⟩

private theorem temperate_hom_plane_pointwise
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z))
    (g : PoincareCover) (s₀ : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ (y : Fin 2 → ℝ) (u : Fin 4 → ℝ),
      |K (u, LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤
        C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
  obtain ⟨N, C₀, hC₀, hb0⟩ := hasTemperateGrowth_slice_bound hK 0
  obtain ⟨R₀, C₁, hR₀4, hC₁1, hlow⟩ := poincareEdgeParam_lorentzInner_lower g s₀
  let M_bd : ℝ := max (C₁ * (1 + R₀)) (8 * C₁)
  have hM_nn : 0 ≤ M_bd := le_trans (by positivity) (le_max_left _ _)
  let K_c : ℝ := C₀ * (1 + M_bd) ^ N * max ((1 + R₀) ^ d) ((8 : ℝ) ^ d)
  refine ⟨N, K_c, by positivity, fun s hs y u => ?_⟩
  have h0_bound : ∀ z : Fin 4 → ℝ, ‖z‖ ≤ M_bd →
      |K (u, z)| ≤ C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N := fun z hz => by
    have h1 := hb0 u z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 : 1 + ‖u‖ + ‖z‖ ≤ (1 + M_bd) * (1 + ‖u‖) := by
      nlinarith [norm_nonneg u, norm_nonneg z]
    calc |K (u, z)| ≤ C₀ * (1 + ‖u‖ + ‖z‖) ^ N := h1
      _ ≤ C₀ * ((1 + M_bd) * (1 + ‖u‖)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 N) hC₀
      _ = C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N := by rw [mul_pow]; ring
  set x := LinearizedAreaIdentity.poincareEdgeParam g s y
  have hx_norm : ‖x‖ ≤ C₁ * (1 + ‖y‖) := (hlow s hs y).1
  by_cases hy : ‖y‖ < R₀
  · have hx_le : ‖x‖ ≤ M_bd := by
      calc ‖x‖ ≤ C₁ * (1 + ‖y‖) := hx_norm
        _ ≤ C₁ * (1 + R₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ M_bd := le_max_left _ _
    have h1y_le : (1 + ‖y‖) ^ d ≤ (1 + R₀) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ d)]
    calc |K (u, x)| * (1 + ‖y‖) ^ d
        ≤ (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) * (1 + R₀) ^ d :=
          mul_le_mul (h0_bound x hx_le) h1y_le (by positivity) (by positivity)
      _ ≤ (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) * max ((1 + R₀) ^ d) ((8 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = K_c * (1 + ‖u‖) ^ N := by dsimp only [K_c]; ring
  · push Not at hy
    obtain ⟨hli_half, hli_gt8⟩ := (hlow s hs y).2 hy
    change (1 / 2) * ‖y‖ ^ 2 ≤ lorentzInner x x at hli_half
    change 8 < lorentzInner x x at hli_gt8
    let t : ℝ := Real.sqrt (lorentzInner x x) / 2
    have hli_pos : 0 < lorentzInner x x := by linarith
    have ht_ge1 : 1 ≤ t := by
      have hsq : 2 < Real.sqrt (lorentzInner x x) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      dsimp only [t]; linarith
    have ht_pos : 0 < t := by linarith
    have h1y_le_8t : 1 + ‖y‖ ≤ 8 * t := by
      have h1 : (‖y‖ / 3) ^ 2 ≤ t ^ 2 := by
        dsimp only [t]; rw [div_pow, div_pow, Real.sq_sqrt hli_pos.le]; norm_num; linarith
      have h2 : ‖y‖ / 3 ≤ t := by nlinarith [norm_nonneg y, ht_pos]
      linarith
    let z : Fin 4 → ℝ := t⁻¹ • x
    have htz : t • z = x := by simp [z, smul_smul, mul_inv_cancel₀ ht_pos.ne']
    have hz_li : lorentzInner z z = 4 := by
      dsimp only [z]
      rw [lorentzInner_smul_self, inv_pow]
      have ht2 : t ^ 2 = lorentzInner x x / 4 := by
        dsimp only [t]; rw [div_pow, Real.sq_sqrt hli_pos.le]; norm_num
      rw [ht2]
      field_simp [hli_pos.ne']
    have hz_norm : ‖z‖ ≤ M_bd := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      have hdiv : C₁ * (1 + ‖y‖) / t ≤ 8 * C₁ := by
        rw [div_le_iff₀ ht_pos]
        nlinarith
      calc t⁻¹ * ‖x‖ ≤ t⁻¹ * (C₁ * (1 + ‖y‖)) :=
            mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr ht_pos.le)
        _ = C₁ * (1 + ‖y‖) / t := by ring
        _ ≤ 8 * C₁ := hdiv
        _ ≤ M_bd := le_max_right _ _
    have hKeq : K (u, x) = t⁻¹ ^ d * K (u, z) := by
      rw [← htz]
      exact hhom u z t (by linarith) ht_ge1
    have hinv_le : t⁻¹ ≤ 8 / (1 + ‖y‖) := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht_pos (by positivity : 0 < 1 + ‖y‖)]
      linarith
    rw [hKeq, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ht_pos) d)]
    calc t⁻¹ ^ d * |K (u, z)|
        ≤ (8 / (1 + ‖y‖)) ^ d * (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) :=
          mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hinv_le d)
            (h0_bound z hz_norm) (abs_nonneg _) (by positivity)
      _ = (C₀ * (1 + M_bd) ^ N * (8 : ℝ) ^ d) * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
          rw [div_pow]; ring
      _ ≤ K_c * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
          dsimp only [K_c]
          gcongr
          exact le_max_right _ _

private theorem temperate_hom_integral_plane_decay (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum,
      (1 + ‖p‖) ^ M * |w p| ≤ C)
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z))
    (g : PoincareCover) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |∫ p : PauliJordan.Momentum,
          w p * K (modeVelocity4 m hm p, LinearizedAreaIdentity.poincareEdgeParam g s y)
          ∂(massShellMeasure m hm)| ≤ C / (1 + ‖y‖) ^ d := by
  obtain ⟨N, C₀, hC₀, hb⟩ := temperate_hom_plane_pointwise hK hhom g s₀
  let A : ℝ := 1 + (1 + 1 / m)
  have hA_pos : 0 < A := by positivity
  let I_N : ℝ := ∫ p : PauliJordan.Momentum, |w p| * (1 + ‖p‖) ^ N ∂(massShellMeasure m hm)
  have hI_nn : 0 ≤ I_N := integral_nonneg fun p => by positivity
  refine ⟨C₀ * A ^ N * I_N, by positivity, fun s hs y => ?_⟩
  have hint_dom : Integrable (fun p : PauliJordan.Momentum =>
      (C₀ * A ^ N / (1 + ‖y‖) ^ d) * (|w p| * (1 + ‖p‖) ^ N)) (massShellMeasure m hm) :=
    (integrable_poly_weight_massShell m hm hw_cont hw_dec N).const_mul _
  have hint_lhs : Integrable (fun p : PauliJordan.Momentum =>
      w p * K (modeVelocity4 m hm p, LinearizedAreaIdentity.poincareEdgeParam g s y))
      (massShellMeasure m hm) :=
    integrable_weight_mul_temperate m hm hw_cont hw_dec hK _
  calc |∫ p : PauliJordan.Momentum,
          w p * K (modeVelocity4 m hm p, LinearizedAreaIdentity.poincareEdgeParam g s y)
          ∂(massShellMeasure m hm)|
      ≤ ∫ p : PauliJordan.Momentum,
          |w p * K (modeVelocity4 m hm p, LinearizedAreaIdentity.poincareEdgeParam g s y)|
          ∂(massShellMeasure m hm) := abs_integral_le_integral_abs
    _ ≤ ∫ p : PauliJordan.Momentum,
          (C₀ * A ^ N / (1 + ‖y‖) ^ d) * (|w p| * (1 + ‖p‖) ^ N)
          ∂(massShellMeasure m hm) := by
        refine integral_mono hint_lhs.abs hint_dom fun p => ?_
        rw [abs_mul]
        have hu : 1 + ‖modeVelocity4 m hm p‖ ≤ A * (1 + ‖p‖) := by
          have h1 := modeVelocity4_norm_le m hm p
          dsimp only [A]; nlinarith [norm_nonneg p, one_div_pos.mpr hm]
        calc |w p| * |K (modeVelocity4 m hm p, LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ |w p| * (C₀ * (1 + ‖modeVelocity4 m hm p‖) ^ N / (1 + ‖y‖) ^ d) :=
              mul_le_mul_of_nonneg_left (hb s hs y (modeVelocity4 m hm p)) (abs_nonneg _)
          _ ≤ |w p| * (C₀ * (A * (1 + ‖p‖)) ^ N / (1 + ‖y‖) ^ d) := by
              gcongr
          _ = (C₀ * A ^ N / (1 + ‖y‖) ^ d) * (|w p| * (1 + ‖p‖) ^ N) := by
              rw [mul_pow]; ring
    _ = C₀ * A ^ N * I_N / (1 + ‖y‖) ^ d := by
        rw [integral_const_mul]; dsimp only [I_N]; ring

private theorem smoothUnitMassGauge_hom (a : Fin 4) :
    ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      smoothUnitMassGauge u (t • z) a = t⁻¹ ^ 0 * smoothUnitMassGauge u z a := by
  intro u z t hz ht
  have ht_pos : 0 < t := by linarith
  have htz : 2 < lorentzInner (t • z) (t • z) := by
    rw [lorentzInner_smul_self]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  have hsz_pos : 0 < lorentzInner z z := by linarith
  unfold smoothUnitMassGauge
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, pow_zero, one_mul]
  unfold rawUnitMassGauge
  dsimp only
  rw [lorentzInner_smul_self, lorentzInner_smul_left, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht_pos.le]
  have hw : t * lorentzInner z u / (t * Real.sqrt (lorentzInner z z)) =
      lorentzInner z u / Real.sqrt (lorentzInner z z) := by
    field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hsz_pos).ne']
  rw [hw]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hsz_pos).ne']

private theorem pureGauge_convergentAreaGauge_plane_uniform_decay
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (g : PoincareCover) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) z a b)
          (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) z a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  let ξM : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z a =>
    ∫ p : PauliJordan.Momentum,
      monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) z a
      ∂(massShellMeasure m hm)
  let ξD : Fin 3 → (Fin 4 → ℝ) → Fin 4 → ℝ := fun j z a =>
    ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ z a
      ∂(massShellMeasure m hm)
  have hM_sm : ∀ a, ContDiff ℝ ∞ (fun z => ξM z a) := fun a =>
    (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
      (smoothUnitMassGauge_pair_hasTemperateGrowth a)).1
  have hD_sm : ∀ j a, ContDiff ℝ ∞ (fun z => ξD j z a) := fun j a =>
    (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a)).1
  have hξ_eq : ∀ a : Fin 4, (fun z => convergentAreaGauge m hm G f z a) =
      fun z => ξM z a + (ξD 0 z a + (ξD 1 z a + ξD 2 z a)) := fun a => by
    funext z
    rw [convergentAreaGauge_eq_sum_integrals, Fin.sum_univ_three]
    ring
  have hpd_split : ∀ (φ ψ : (Fin 4 → ℝ) → ℝ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      ∀ i, pd i (fun z => φ z + ψ z) = fun z => pd i φ z + pd i ψ z := fun φ ψ hφ hψ i =>
    funext fun z => pd_add (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z) i
  have hpd_cont : ∀ (φ : (Fin 4 → ℝ) → ℝ), ContDiff ℝ ∞ φ → ∀ i, ContDiff ℝ ∞ (pd i φ) :=
    fun φ hφ i => contDiffOn_univ.mp (smooth_pd isOpen_univ hφ.contDiffOn i)
  have hM_pd : ∀ (a i₁ i₂ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |pd i₁ (pd i₂ (fun z => ξM z a)) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤
        C / (1 + ‖y‖) ^ 2 := by
    intro a i₁ i₂
    have hK0 := smoothUnitMassGauge_pair_hasTemperateGrowth a
    have hK1 := hasTemperateGrowth_pd_pair hK0 i₂
    have hK2 := hasTemperateGrowth_pd_pair hK1 i₁
    have hhom1 := hom_inv_pow_pd hK0 (smoothUnitMassGauge_hom a) i₂
    have hhom2 := hom_inv_pow_pd hK1 hhom1 i₁
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm hm_cont hm_dec hK2 hhom2 g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    have h1 : pd i₂ (fun z => ξM z a) = fun z => ∫ p, monopoleWeight m hm G f p *
        pd i₂ (fun w => smoothUnitMassGauge (modeVelocity4 m hm p) w a) z
        ∂(massShellMeasure m hm) :=
      funext fun z => (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec hK0).2 i₂ z
    rw [h1, (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec hK1).2 i₁]
    exact hC s hs y
  have hM_pd3 : ∀ (a i₁ i₂ i₃ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd i₁ (pd i₂ (pd i₃ (fun z => ξM z a)))
            (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro a i₁ i₂ i₃
    have hK0 := smoothUnitMassGauge_pair_hasTemperateGrowth a
    have hK1 := hasTemperateGrowth_pd_pair hK0 i₃
    have hK2 := hasTemperateGrowth_pd_pair hK1 i₂
    have hK3 := hasTemperateGrowth_pd_pair hK2 i₁
    have hhom1 := hom_inv_pow_pd hK0 (smoothUnitMassGauge_hom a) i₃
    have hhom2 := hom_inv_pow_pd hK1 hhom1 i₂
    have hhom3 := hom_inv_pow_pd hK2 hhom2 i₁
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm hm_cont hm_dec hK3 hhom3 g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    have h1 : pd i₃ (fun z => ξM z a) = fun z => ∫ p, monopoleWeight m hm G f p *
        pd i₃ (fun w => smoothUnitMassGauge (modeVelocity4 m hm p) w a) z
        ∂(massShellMeasure m hm) :=
      funext fun z => (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec hK0).2 i₃ z
    have h2 : pd i₂ (pd i₃ (fun z => ξM z a)) = fun z => ∫ p, monopoleWeight m hm G f p *
        pd i₂ (fun w => pd i₃ (fun v => smoothUnitMassGauge (modeVelocity4 m hm p) v a) w) z
        ∂(massShellMeasure m hm) := by
      rw [h1]; exact funext fun z =>
        (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec hK1).2 i₂ z
    rw [h2, (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec hK2).2 i₁]
    exact hC s hs y
  have hD_pd : ∀ (j : Fin 3) (a i₁ i₂ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd i₁ (pd i₂ (fun z => ξD j z a)) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤
          C / (1 + ‖y‖) ^ 2 := by
    intro j a i₁ i₂
    have hK0 := smoothUnitMassGauge_pair_hasTemperateGrowth a
    have hKd : Function.HasTemperateGrowth
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothDipoleGauge p.1 j.succ p.2 a) :=
      smoothDipoleGauge_pair_hasTemperateGrowth j.succ a
    have hK1 := hasTemperateGrowth_pd_pair hKd i₂
    have hK2 := hasTemperateGrowth_pd_pair hK1 i₁
    have hhomd := hom_inv_pow_pd hK0 (smoothUnitMassGauge_hom a) j.succ
    have hhom1 := hom_inv_pow_pd hKd hhomd i₂
    have hhom2 := hom_inv_pow_pd hK1 hhom1 i₁
    obtain ⟨C, hC0, hC⟩ :=
      temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j) hK2 hhom2 g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    have h1 : pd i₂ (fun z => ξD j z a) = fun z => ∫ p, dipoleWeight m hm G f j p *
        pd i₂ (fun w => smoothDipoleGauge (modeVelocity4 m hm p) j.succ w a) z
        ∂(massShellMeasure m hm) :=
      funext fun z => (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hKd).2 i₂ z
    rw [h1, (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hK1).2 i₁]
    have h32 : C / (1 + ‖y‖) ^ 3 ≤ C / (1 + ‖y‖) ^ 2 :=
      div_le_div_of_nonneg_left hC0 (by positivity)
        (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega))
    exact (hC s hs y).trans h32
  have hD_pd3 : ∀ (j : Fin 3) (a i₁ i₂ i₃ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd i₁ (pd i₂ (pd i₃ (fun z => ξD j z a)))
            (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro j a i₁ i₂ i₃
    have hK0 := smoothUnitMassGauge_pair_hasTemperateGrowth a
    have hKd := smoothDipoleGauge_pair_hasTemperateGrowth j.succ a
    have hK1 := hasTemperateGrowth_pd_pair hKd i₃
    have hK2 := hasTemperateGrowth_pd_pair hK1 i₂
    have hK3 := hasTemperateGrowth_pd_pair hK2 i₁
    have hhomd := hom_inv_pow_pd hK0 (smoothUnitMassGauge_hom a) j.succ
    have hhom1 := hom_inv_pow_pd hKd hhomd i₃
    have hhom2 := hom_inv_pow_pd hK1 hhom1 i₂
    have hhom3 := hom_inv_pow_pd hK2 hhom2 i₁
    obtain ⟨C, hC0, hC⟩ :=
      temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j) hK3 hhom3 g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    have h1 : pd i₃ (fun z => ξD j z a) = fun z => ∫ p, dipoleWeight m hm G f j p *
        pd i₃ (fun w => smoothDipoleGauge (modeVelocity4 m hm p) j.succ w a) z
        ∂(massShellMeasure m hm) :=
      funext fun z => (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hKd).2 i₃ z
    have h2 : pd i₂ (pd i₃ (fun z => ξD j z a)) = fun z => ∫ p, dipoleWeight m hm G f j p *
        pd i₂ (fun w => pd i₃ (fun v => smoothDipoleGauge (modeVelocity4 m hm p) j.succ v a) w) z
        ∂(massShellMeasure m hm) := by
      rw [h1]; exact funext fun z =>
        (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hK1).2 i₂ z
    rw [h2, (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hK2).2 i₁]
    have h43 : C / (1 + ‖y‖) ^ 4 ≤ C / (1 + ‖y‖) ^ 3 :=
      div_le_div_of_nonneg_left hC0 (by positivity)
        (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega))
    exact (hC s hs y).trans h43
  have hξ_pd2 : ∀ (a i₁ i₂ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |pd i₁ (pd i₂ (fun z => convergentAreaGauge m hm G f z a))
          (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 := by
    intro a i₁ i₂
    obtain ⟨CM, hCM0, hCM⟩ := hM_pd a i₁ i₂
    obtain ⟨C0, hC00, hC0⟩ := hD_pd 0 a i₁ i₂
    obtain ⟨C1, hC10, hC1⟩ := hD_pd 1 a i₁ i₂
    obtain ⟨C2, hC20, hC2⟩ := hD_pd 2 a i₁ i₂
    refine ⟨CM + C0 + C1 + C2, by linarith, fun s hs y => ?_⟩
    rw [hξ_eq a,
      hpd_split _ _ (hM_sm a) ((hD_sm 0 a).add ((hD_sm 1 a).add (hD_sm 2 a))) i₂,
      hpd_split _ _ (hD_sm 0 a) ((hD_sm 1 a).add (hD_sm 2 a)) i₂,
      hpd_split _ _ (hD_sm 1 a) (hD_sm 2 a) i₂,
      hpd_split _ _ (hpd_cont _ (hM_sm a) i₂)
        ((hpd_cont _ (hD_sm 0 a) i₂).add ((hpd_cont _ (hD_sm 1 a) i₂).add
          (hpd_cont _ (hD_sm 2 a) i₂))) i₁,
      hpd_split _ _ (hpd_cont _ (hD_sm 0 a) i₂)
        ((hpd_cont _ (hD_sm 1 a) i₂).add (hpd_cont _ (hD_sm 2 a) i₂)) i₁,
      hpd_split _ _ (hpd_cont _ (hD_sm 1 a) i₂) (hpd_cont _ (hD_sm 2 a) i₂) i₁]
    have htri : ∀ x₀ x₁ x₂ x₃ : ℝ, |x₀ + (x₁ + (x₂ + x₃))| ≤ |x₀| + (|x₁| + (|x₂| + |x₃|)) :=
      fun x₀ x₁ x₂ x₃ => (abs_add_le x₀ _).trans (add_le_add le_rfl
        ((abs_add_le x₁ _).trans (add_le_add le_rfl (abs_add_le x₂ x₃))))
    have hsum := add_le_add (hCM s hs y) (add_le_add (hC0 s hs y)
      (add_le_add (hC1 s hs y) (hC2 s hs y)))
    have hdiv : CM / (1 + ‖y‖) ^ 2 + (C0 / (1 + ‖y‖) ^ 2 +
        (C1 / (1 + ‖y‖) ^ 2 + C2 / (1 + ‖y‖) ^ 2)) = (CM + C0 + C1 + C2) / (1 + ‖y‖) ^ 2 := by ring
    exact (htri _ _ _ _).trans (hsum.trans_eq hdiv)
  have hξ_pd3 : ∀ (a i₁ i₂ i₃ : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd i₁ (pd i₂ (pd i₃ (fun z => convergentAreaGauge m hm G f z a)))
            (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro a i₁ i₂ i₃
    obtain ⟨CM, hCM0, hCM⟩ := hM_pd3 a i₁ i₂ i₃
    obtain ⟨C0, hC00, hC0⟩ := hD_pd3 0 a i₁ i₂ i₃
    obtain ⟨C1, hC10, hC1⟩ := hD_pd3 1 a i₁ i₂ i₃
    obtain ⟨C2, hC20, hC2⟩ := hD_pd3 2 a i₁ i₂ i₃
    refine ⟨CM + C0 + C1 + C2, by linarith, fun s hs y => ?_⟩
    rw [hξ_eq a,
      hpd_split _ _ (hM_sm a) ((hD_sm 0 a).add ((hD_sm 1 a).add (hD_sm 2 a))) i₃,
      hpd_split _ _ (hD_sm 0 a) ((hD_sm 1 a).add (hD_sm 2 a)) i₃,
      hpd_split _ _ (hD_sm 1 a) (hD_sm 2 a) i₃,
      hpd_split _ _ (hpd_cont _ (hM_sm a) i₃)
        ((hpd_cont _ (hD_sm 0 a) i₃).add ((hpd_cont _ (hD_sm 1 a) i₃).add
          (hpd_cont _ (hD_sm 2 a) i₃))) i₂,
      hpd_split _ _ (hpd_cont _ (hD_sm 0 a) i₃)
        ((hpd_cont _ (hD_sm 1 a) i₃).add (hpd_cont _ (hD_sm 2 a) i₃)) i₂,
      hpd_split _ _ (hpd_cont _ (hD_sm 1 a) i₃) (hpd_cont _ (hD_sm 2 a) i₃) i₂,
      hpd_split _ _ (hpd_cont _ (hpd_cont _ (hM_sm a) i₃) i₂)
        ((hpd_cont _ (hpd_cont _ (hD_sm 0 a) i₃) i₂).add
          ((hpd_cont _ (hpd_cont _ (hD_sm 1 a) i₃) i₂).add
            (hpd_cont _ (hpd_cont _ (hD_sm 2 a) i₃) i₂))) i₁,
      hpd_split _ _ (hpd_cont _ (hpd_cont _ (hD_sm 0 a) i₃) i₂)
        ((hpd_cont _ (hpd_cont _ (hD_sm 1 a) i₃) i₂).add
          (hpd_cont _ (hpd_cont _ (hD_sm 2 a) i₃) i₂)) i₁,
      hpd_split _ _ (hpd_cont _ (hpd_cont _ (hD_sm 1 a) i₃) i₂)
        (hpd_cont _ (hpd_cont _ (hD_sm 2 a) i₃) i₂) i₁]
    have htri : ∀ x₀ x₁ x₂ x₃ : ℝ, |x₀ + (x₁ + (x₂ + x₃))| ≤ |x₀| + (|x₁| + (|x₂| + |x₃|)) :=
      fun x₀ x₁ x₂ x₃ => (abs_add_le x₀ _).trans (add_le_add le_rfl
        ((abs_add_le x₁ _).trans (add_le_add le_rfl (abs_add_le x₂ x₃))))
    have hsum := add_le_add (hCM s hs y) (add_le_add (hC0 s hs y)
      (add_le_add (hC1 s hs y) (hC2 s hs y)))
    have hdiv : CM / (1 + ‖y‖) ^ 3 + (C0 / (1 + ‖y‖) ^ 3 +
        (C1 / (1 + ‖y‖) ^ 3 + C2 / (1 + ‖y‖) ^ 3)) = (CM + C0 + C1 + C2) / (1 + ‖y‖) ^ 3 := by ring
    exact (htri _ _ _ _).trans (hsum.trans_eq hdiv)
  choose B2 hB20 hB2 using hξ_pd2
  choose B3 hB30 hB3 using hξ_pd3
  let Ctot : ℝ := 2 * (∑ a : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, B2 a i₁ i₂ +
    ∑ a : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4, B3 a i₁ i₂ i₃)
  have hB2_le : ∀ a i₁ i₂, B2 a i₁ i₂ ≤
      ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, B2 a' j₁ j₂ := fun a i₁ i₂ => by
    have h1 : B2 a i₁ i₂ ≤ ∑ j₂ : Fin 4, B2 a i₁ j₂ :=
      Finset.single_le_sum (fun _ _ => hB20 a i₁ _) (Finset.mem_univ i₂)
    have h2 : (∑ j₂ : Fin 4, B2 a i₁ j₂) ≤ ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, B2 a j₁ j₂ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hB20 a _ _) (Finset.mem_univ i₁)
    have h3 : (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, B2 a j₁ j₂) ≤
        ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, B2 a' j₁ j₂ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hB20 _ _ _) (Finset.mem_univ a)
    linarith
  have hB3_le : ∀ a i₁ i₂ i₃, B3 a i₁ i₂ i₃ ≤
      ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a' j₁ j₂ j₃ :=
    fun a i₁ i₂ i₃ => by
      have h1 : B3 a i₁ i₂ i₃ ≤ ∑ j₃ : Fin 4, B3 a i₁ i₂ j₃ :=
        Finset.single_le_sum (fun _ _ => hB30 a i₁ i₂ _) (Finset.mem_univ i₃)
      have h2 : (∑ j₃ : Fin 4, B3 a i₁ i₂ j₃) ≤ ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a i₁ j₂ j₃ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hB30 a i₁ _ _)
          (Finset.mem_univ i₂)
      have h3 : (∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a i₁ j₂ j₃) ≤
          ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a j₁ j₂ j₃ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => hB30 a _ _ _) (Finset.mem_univ i₁)
      have h4 : (∑ j₁ : Fin 4, ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a j₁ j₂ j₃) ≤
          ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a' j₁ j₂ j₃ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB30 _ _ _ _) (Finset.mem_univ a)
      linarith
  have hξ_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun z => convergentAreaGauge m hm G f z a) := fun a => by
    rw [hξ_eq a]
    exact (hM_sm a).add ((hD_sm 0 a).add ((hD_sm 1 a).add (hD_sm 2 a)))
  refine ⟨Ctot, by
    dsimp only [Ctot]
    have s2 : 0 ≤ ∑ a : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, B2 a i₁ i₂ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hB20 _ _ _
    have s3 : 0 ≤ ∑ a : Fin 4, ∑ i₁ : Fin 4, ∑ i₂ : Fin 4, ∑ i₃ : Fin 4, B3 a i₁ i₂ i₃ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hB30 _ _ _ _
    linarith, fun s hs y a b c d => ?_⟩
  have hpg_fun : (fun z => LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) z a b) =
      fun z => pd a (fun w => convergentAreaGauge m hm G f w b) z +
        pd b (fun w => convergentAreaGauge m hm G f w a) z := rfl
  constructor
  · rw [hpg_fun, hpd_split _ _ (hpd_cont _ (hξ_sm b) a) (hpd_cont _ (hξ_sm a) b) c]
    have h1 := hB2 b c a s hs y
    have h2 := hB2 a c b s hs y
    have hle : B2 b c a + B2 a c b ≤ Ctot := by
      have s3 : 0 ≤ ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, ∑ j₃ : Fin 4, B3 a' j₁ j₂ j₃ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => hB30 _ _ _ _
      dsimp only [Ctot]; linarith [hB2_le b c a, hB2_le a c b]
    calc |pd c (pd a (fun w => convergentAreaGauge m hm G f w b)) _ +
            pd c (pd b (fun w => convergentAreaGauge m hm G f w a)) _|
        ≤ |pd c (pd a (fun w => convergentAreaGauge m hm G f w b)) _| +
            |pd c (pd b (fun w => convergentAreaGauge m hm G f w a)) _| := abs_add_le _ _
      _ ≤ B2 b c a / (1 + ‖y‖) ^ 2 + B2 a c b / (1 + ‖y‖) ^ 2 := add_le_add h1 h2
      _ = (B2 b c a + B2 a c b) / (1 + ‖y‖) ^ 2 := by ring
      _ ≤ Ctot / (1 + ‖y‖) ^ 2 := div_le_div_of_nonneg_right hle (by positivity)
  · rw [hpg_fun, hpd_split _ _ (hpd_cont _ (hξ_sm b) a) (hpd_cont _ (hξ_sm a) b) d,
      hpd_split _ _ (hpd_cont _ (hpd_cont _ (hξ_sm b) a) d)
        (hpd_cont _ (hpd_cont _ (hξ_sm a) b) d) c]
    have h1 := hB3 b c d a s hs y
    have h2 := hB3 a c d b s hs y
    have hle : B3 b c d a + B3 a c d b ≤ Ctot := by
      have s2 : 0 ≤ ∑ a' : Fin 4, ∑ j₁ : Fin 4, ∑ j₂ : Fin 4, B2 a' j₁ j₂ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => hB20 _ _ _
      dsimp only [Ctot]; linarith [hB3_le b c d a, hB3_le a c d b]
    calc |pd c (pd d (pd a (fun w => convergentAreaGauge m hm G f w b))) _ +
            pd c (pd d (pd b (fun w => convergentAreaGauge m hm G f w a))) _|
        ≤ |pd c (pd d (pd a (fun w => convergentAreaGauge m hm G f w b))) _| +
            |pd c (pd d (pd b (fun w => convergentAreaGauge m hm G f w a))) _| := abs_add_le _ _
      _ ≤ B3 b c d a / (1 + ‖y‖) ^ 3 + B3 a c d b / (1 + ‖y‖) ^ 3 := add_le_add h1 h2
      _ = (B3 b c d a + B3 a c d b) / (1 + ‖y‖) ^ 3 := by ring
      _ ≤ Ctot / (1 + ‖y‖) ^ 3 := div_le_div_of_nonneg_right hle (by positivity)

private theorem convergentAreaSolution_admissible
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    LinearizedAreaIdentity.AdmissiblePerturbation (convergentAreaSolution m hm G f) := by
  have hgrav_adm := admissible_of_existence
    (LinearizedEinsteinExistence.gravitySolution_admissible m hm G f)
  have hξ_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun z => convergentAreaGauge m hm G f z a) := fun a => by
    have heq : (fun x => convergentAreaGauge m hm G f x a) =
        fun x =>
          (∫ p : PauliJordan.Momentum,
            monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) x a
            ∂(massShellMeasure m hm)) +
          ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
            dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a
            ∂(massShellMeasure m hm) :=
      funext fun x => convergentAreaGauge_eq_sum_integrals m hm G f x a
    rw [heq]
    have hm_cont : Continuous (monopoleWeight m hm G f) := by
      unfold monopoleWeight
      exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
    have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
      fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
    have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
      unfold dipoleWeight
      let gs := massShellRestrictionSchwartz m hm f
      have hfg : massShellRestrictionFn m hm f = ⇑gs :=
        funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
      rw [hfg]
      exact continuous_const.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp gs.continuous).mul
          ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
    have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
      let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
    exact (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
      (smoothUnitMassGauge_pair_hasTemperateGrowth a)).1.add (ContDiff.sum fun j _ =>
        (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
          (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a)).1)
  have hpg_sm : Smooth Set.univ (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) :=
    smooth_pureGauge hξ_sm
  refine ⟨hgrav_adm.smooth.add hpg_sm, ?_, ?_, ?_⟩
  · intro x
    unfold convergentAreaSolution LinearizedAreaIdentity.gaugeTransform
    rw [Matrix.transpose_add, hgrav_adm.symm x]
    congr 1
    ext a b
    simp [LinearizedAreaIdentity.pureGauge, add_comm]
  · intro g s
    obtain ⟨Cg, hCg⟩ := hgrav_adm.plane_deriv_decay g s
    obtain ⟨Cp, hCp0, hCp⟩ :=
      pureGauge_convergentAreaGauge_plane_uniform_decay m hm G f g s
    refine ⟨max Cg 0 + Cp, fun y a b c d => ?_⟩
    have hs_mem : s ∈ Set.Icc (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
    have hfun : (fun z => convergentAreaSolution m hm G f z a b) =
        fun z => LinearizedEinsteinExistence.gravitySolution m hm G f z a b +
          LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) z a b := rfl
    have hpd1 : ∀ i, pd i (fun z => convergentAreaSolution m hm G f z a b) =
        fun z => pd i (fun w => LinearizedEinsteinExistence.gravitySolution m hm G f w a b) z +
          pd i (fun w => LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) w a b) z :=
      fun i => funext fun z => by
        rw [hfun]
        exact pd_add (hgrav_adm.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b)
          (hpg_sm.apply_differentiableAt isOpen_univ (mem_univ z) a b) i
    constructor
    · rw [hpd1 c]
      have h1 := (hCg y a b c d).1.trans
        (div_le_div_of_nonneg_right (le_max_left Cg 0) (by positivity))
      have h2 := (hCp s hs_mem y a b c d).1
      calc |pd c _ _ + pd c _ _|
          ≤ |pd c _ _| + |pd c _ _| := abs_add_le _ _
        _ ≤ max Cg 0 / (1 + ‖y‖) ^ 2 + Cp / (1 + ‖y‖) ^ 2 := add_le_add h1 h2
        _ = (max Cg 0 + Cp) / (1 + ‖y‖) ^ 2 := by ring
    · rw [hpd1 d, pd_add
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hgrav_adm.smooth a b) d) (mem_univ _))
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hpg_sm a b) d) (mem_univ _)) c]
      have h1 := (hCg y a b c d).2.trans
        (div_le_div_of_nonneg_right (le_max_left Cg 0) (by positivity))
      have h2 := (hCp s hs_mem y a b c d).2
      calc |pd c _ _ + pd c _ _|
          ≤ |pd c _ _| + |pd c _ _| := abs_add_le _ _
        _ ≤ max Cg 0 / (1 + ‖y‖) ^ 3 + Cp / (1 + ‖y‖) ^ 3 := add_le_add h1 h2
        _ = (max Cg 0 + Cp) / (1 + ‖y‖) ^ 3 := by ring
  · intro g
    have hricci_eq : ∀ z : Fin 4 → ℝ,
        LinearizedAreaIdentity.linRicciMatrix (convergentAreaSolution m hm G f) z =
          LinearizedAreaIdentity.linRicciMatrix
            (LinearizedEinsteinExistence.gravitySolution m hm G f) z := fun z => by
      ext a b
      unfold LinearizedAreaIdentity.linRicciMatrix convergentAreaSolution
        LinearizedAreaIdentity.gaugeTransform
      simp only [Matrix.of_apply]
      rw [linRicci_add hgrav_adm.smooth hpg_sm,
        (EntropyAreaControls.linRiemann_pureGauge_eq_zero hξ_sm z).2.2.1 a b, add_zero]
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (convergentAreaSolution m hm G f)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => quad (LinearizedAreaIdentity.linRicciMatrix
            (LinearizedEinsteinExistence.gravitySolution m hm G f)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) :=
      funext fun z => by rw [hricci_eq]
    rw [hfun]
    exact hgrav_adm.ricci_null_hyperplane_integrable g

private def invSqrt1Sq (w : ℝ) : ℝ := (1 + w ^ 2) ^ (-(1 : ℝ) / 2)

private theorem invSqrt1Sq_hasTemperateGrowth : Function.HasTemperateGrowth invSqrt1Sq := by
  have heq : invSqrt1Sq = fun w : ℝ => (1 + ‖w‖ ^ 2) ^ (-(1 : ℝ) / 2) := by
    funext w; simp [invSqrt1Sq]
  rw [heq]
  exact Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-(1 : ℝ) / 2)

private def smoothH0 (u x : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  cutoff1 (lorentzInner x x) *
    (2 * invSqrtSafe (lorentzInner x x) *
      invSqrt1Sq (lorentzInner x u * invSqrtSafe (lorentzInner x x)) *
      (minkowskiMat (d := 4) a b +
        2 * (minkowskiMat (d := 4) a a * u a) * (minkowskiMat (d := 4) b b * u b)))

private def smoothDipoleH0 (u : Fin 4 → ℝ) (c : Fin 4) (x : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  pd c (fun z => smoothH0 u z a b) x

private def smoothHE (u x : Fin 4 → ℝ) : ℝ :=
  cutoff1 (lorentzInner x x) *
    (-4 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) *
      invSqrtSafe (lorentzInner x x) ^ 5 *
      invSqrt1Sq (lorentzInner x u * invSqrtSafe (lorentzInner x x)))

private theorem smoothH0_eq_h0Unit_of_gt (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x)
    (a b : Fin 4) :
    smoothH0 u x a b = h0Unit u x a b := by
  have hs : 0 < lorentzInner x x := by linarith
  have hsq : 0 < Real.sqrt (lorentzInner x x) := Real.sqrt_pos.mpr hs
  have hr_sq : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) :=
    Real.sqrt_pos.mpr hr_sq
  have hcut : cutoff1 (lorentzInner x x) = 1 := by
    unfold cutoff1; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hisq : invSqrtSafe (lorentzInner x x) = 1 / Real.sqrt (lorentzInner x x) := by
    unfold invSqrtSafe
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
  have h1sq : invSqrt1Sq (lorentzInner x u * (1 / Real.sqrt (lorentzInner x x))) =
      Real.sqrt (lorentzInner x x) / Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) := by
    unfold invSqrt1Sq
    have hbase : 1 + (lorentzInner x u * (1 / Real.sqrt (lorentzInner x x))) ^ 2 =
        (lorentzInner x x + lorentzInner x u ^ 2) / lorentzInner x x := by
      rw [mul_one_div, div_pow, Real.sq_sqrt hs.le]
      field_simp [hs.ne']
    rw [hbase, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hr_sq.le, inv_div]
  unfold smoothH0 h0Unit
  rw [hcut, hisq, h1sq, one_mul]
  field_simp [hsq.ne', hr_pos.ne']

private theorem smoothHE_eq_exact_of_gt (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) :
    smoothHE u x =
      -4 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) /
        (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) * lorentzInner x x ^ 2) := by
  have hs : 0 < lorentzInner x x := by linarith
  have hsq : 0 < Real.sqrt (lorentzInner x x) := Real.sqrt_pos.mpr hs
  have hr_sq : 0 < lorentzInner x x + lorentzInner x u ^ 2 := by positivity
  have hr_pos : 0 < Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) :=
    Real.sqrt_pos.mpr hr_sq
  have hcut : cutoff1 (lorentzInner x x) = 1 := by
    unfold cutoff1; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hisq : invSqrtSafe (lorentzInner x x) = 1 / Real.sqrt (lorentzInner x x) := by
    unfold invSqrtSafe
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
  have h1sq : invSqrt1Sq (lorentzInner x u * (1 / Real.sqrt (lorentzInner x x))) =
      Real.sqrt (lorentzInner x x) / Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) := by
    unfold invSqrt1Sq
    have hbase : 1 + (lorentzInner x u * (1 / Real.sqrt (lorentzInner x x))) ^ 2 =
        (lorentzInner x x + lorentzInner x u ^ 2) / lorentzInner x x := by
      rw [mul_one_div, div_pow, Real.sq_sqrt hs.le]
      field_simp [hs.ne']
    rw [hbase, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hr_sq.le, inv_div]
  unfold smoothHE
  rw [hcut, hisq, h1sq, one_mul]
  have hs2 : Real.sqrt (lorentzInner x x) ^ 2 = lorentzInner x x := Real.sq_sqrt hs.le
  have hs4 : Real.sqrt (lorentzInner x x) ^ 4 = lorentzInner x x ^ 2 := by
    calc Real.sqrt (lorentzInner x x) ^ 4
        = (Real.sqrt (lorentzInner x x) ^ 2) ^ 2 := by ring
      _ = lorentzInner x x ^ 2 := by rw [hs2]
  field_simp [hsq.ne', hr_pos.ne', hs.ne']
  rw [hs4]

private theorem smoothH0_pair_hasTemperateGrowth (a b : Fin 4) :
    Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothH0 p.1 p.2 a b) := by
  have hs := lorentzInner_pair_hasTemperateGrowth.2
  have hτ := lorentzInner_pair_hasTemperateGrowth.1
  have hisq : Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => invSqrtSafe (lorentzInner p.2 p.2)) :=
    invSqrtSafe_hasTemperateGrowth.comp hs
  have hw := hτ.mul hisq
  have hua : Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 a) :=
    ((ContinuousLinearMap.proj (R := ℝ) a).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  have hub : Function.HasTemperateGrowth (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 b) :=
    ((ContinuousLinearMap.proj (R := ℝ) b).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasTemperateGrowth
  unfold smoothH0
  exact (cutoff1_hasTemperateGrowth.comp hs).mul
    ((((Function.HasTemperateGrowth.const (2 : ℝ)).mul hisq).mul
        (invSqrt1Sq_hasTemperateGrowth.comp hw)).mul
      ((Function.HasTemperateGrowth.const (minkowskiMat (d := 4) a b)).add
        (((Function.HasTemperateGrowth.const (2 : ℝ)).mul
          ((Function.HasTemperateGrowth.const (minkowskiMat (d := 4) a a)).mul hua)).mul
          ((Function.HasTemperateGrowth.const (minkowskiMat (d := 4) b b)).mul hub))))

private theorem smoothHE_pair_hasTemperateGrowth :
    Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => smoothHE p.1 p.2) := by
  have hs := lorentzInner_pair_hasTemperateGrowth.2
  have hτ := lorentzInner_pair_hasTemperateGrowth.1
  have hisq : Function.HasTemperateGrowth
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => invSqrtSafe (lorentzInner p.2 p.2)) :=
    invSqrtSafe_hasTemperateGrowth.comp hs
  have hw := hτ.mul hisq
  unfold smoothHE
  exact (cutoff1_hasTemperateGrowth.comp hs).mul
    ((((Function.HasTemperateGrowth.const (-4 : ℝ)).mul
        (hs.add ((Function.HasTemperateGrowth.const (2 : ℝ)).mul (hτ.pow 2)))).mul
        (hisq.pow 5)).mul
      (invSqrt1Sq_hasTemperateGrowth.comp hw))

private theorem smoothH0_hom (a b : Fin 4) :
    ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      smoothH0 u (t • z) a b = t⁻¹ ^ 1 * smoothH0 u z a b := by
  intro u z t hz ht
  have ht_pos : 0 < t := by linarith
  have htz : 2 < lorentzInner (t • z) (t • z) := by
    rw [lorentzInner_smul_self]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  rw [smoothH0_eq_h0Unit_of_gt u (t • z) htz, smoothH0_eq_h0Unit_of_gt u z hz]
  unfold h0Unit
  rw [lorentzInner_smul_self, lorentzInner_smul_left]
  have hrt : Real.sqrt (t ^ 2 * lorentzInner z z + (t * lorentzInner z u) ^ 2) =
      t * Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) := by
    rw [show t ^ 2 * lorentzInner z z + (t * lorentzInner z u) ^ 2 =
        t ^ 2 * (lorentzInner z z + lorentzInner z u ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
  rw [hrt, pow_one]
  have hr_pos : 0 < Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  field_simp [ht_pos.ne', hr_pos.ne']

private theorem smoothHE_hom :
    ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      smoothHE u (t • z) = t⁻¹ ^ 3 * smoothHE u z := by
  intro u z t hz ht
  have ht_pos : 0 < t := by linarith
  have htz : 2 < lorentzInner (t • z) (t • z) := by
    rw [lorentzInner_smul_self]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  rw [smoothHE_eq_exact_of_gt u (t • z) htz, smoothHE_eq_exact_of_gt u z hz,
    lorentzInner_smul_self, lorentzInner_smul_left]
  have hrt : Real.sqrt (t ^ 2 * lorentzInner z z + (t * lorentzInner z u) ^ 2) =
      t * Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) := by
    rw [show t ^ 2 * lorentzInner z z + (t * lorentzInner z u) ^ 2 =
        t ^ 2 * (lorentzInner z z + lorentzInner z u ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
  rw [hrt]
  have hs_pos : 0 < lorentzInner z z := by linarith
  have hr_pos : 0 < Real.sqrt (lorentzInner z z + lorentzInner z u ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  field_simp [ht_pos.ne', hs_pos.ne', hr_pos.ne']

private def monopoleApprox (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    ∫ p : PauliJordan.Momentum,
      monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) x a b
      ∂(massShellMeasure m hm)

private def dipoleApprox (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p * smoothDipoleH0 (modeVelocity4 m hm p) j.succ x a b
      ∂(massShellMeasure m hm)

private def approxPerturbation (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  monopoleApprox m hm G f x + dipoleApprox m hm G f x

private def frameQ (Λ : RestrictedLorentzGroup) (x : Fin 4 → ℝ) : ℝ :=
  -(((Λ⁻¹).val *ᵥ x) 0) ^ 2 + (((Λ⁻¹).val *ᵥ x) 1) ^ 2

private theorem tr23_pullback_hExactUnit_eq (Λ : RestrictedLorentzGroup)
    (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) :
    (Λ.valᵀ * Matrix.of (hExactUnit u x) * Λ.val) 2 2 +
      (Λ.valᵀ * Matrix.of (hExactUnit u x) * Λ.val) 3 3 =
      frameQ Λ x * smoothHE u x := by
  have hs_pos : 0 < lorentzInner x x := by linarith
  have hr_pos : 0 < Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hcol : ∀ k : Fin 4,
      ∑ α : Fin 4, Λ.val α k * (minkowskiMat (d := 4) α α * x α) =
        minkowskiMat (d := 4) k k * ((Λ⁻¹).val *ᵥ x) k := fun k => by
    have h1 : ∑ α : Fin 4, Λ.val α k * (minkowskiMat (d := 4) α α * x α) =
        ((Λ.valᵀ * minkowskiMat) *ᵥ x) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
      norm_num
    have h2 : Λ.valᵀ * minkowskiMat = minkowskiMat * (Λ⁻¹).val := by
      calc Λ.valᵀ * minkowskiMat = Λ.valᵀ * minkowskiMat * (Λ.val * (Λ⁻¹).val) := by
            rw [lorentz_mul_inv' Λ, Matrix.mul_one]
        _ = (Λ.valᵀ * minkowskiMat * Λ.val) * (Λ⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = minkowskiMat * (Λ⁻¹).val := by rw [lorentz_transpose_mul_minkowskiMat_mul' Λ]
    rw [h1, h2, ← Matrix.mulVec_mulVec]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, minkowskiMat, minkowskiDiag]
  have hη : ∀ k : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α k * minkowskiMat (d := 4) α β * Λ.val β k =
        minkowskiMat (d := 4) k k := fun k => by
    have h := congrFun (congrFun (lorentz_transpose_mul_minkowskiMat_mul' Λ) k) k
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdiag : ∀ k : Fin 4,
      (Λ.valᵀ * Matrix.of (hExactUnit u x) * Λ.val) k k =
        -(2 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) /
          (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) * lorentzInner x x)) *
        (minkowskiMat (d := 4) k k -
          2 * (minkowskiMat (d := 4) k k * ((Λ⁻¹).val *ᵥ x) k) ^ 2 / lorentzInner x x) := by
    intro k
    have hexp : (Λ.valᵀ * Matrix.of (hExactUnit u x) * Λ.val) k k =
        ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α k * hExactUnit u x α β * Λ.val β k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hexp]
    unfold hExactUnit
    set P := -(2 * (lorentzInner x x + 2 * lorentzInner x u ^ 2) /
      (Real.sqrt (lorentzInner x x + lorentzInner x u ^ 2) * lorentzInner x x))
    have hstep : ∑ α : Fin 4, ∑ β : Fin 4,
        Λ.val α k * (P * (minkowskiMat (d := 4) α β -
          2 * (minkowskiMat (d := 4) α α * x α) * (minkowskiMat (d := 4) β β * x β) /
            lorentzInner x x)) * Λ.val β k =
        P * ((∑ α : Fin 4, ∑ β : Fin 4, Λ.val α k * minkowskiMat (d := 4) α β * Λ.val β k) -
          2 * ((∑ α : Fin 4, Λ.val α k * (minkowskiMat (d := 4) α α * x α)) *
            (∑ β : Fin 4, Λ.val β k * (minkowskiMat (d := 4) β β * x β))) /
            lorentzInner x x) := by
      have hterm : ∀ α β : Fin 4,
          Λ.val α k * (P * (minkowskiMat (d := 4) α β -
            2 * (minkowskiMat (d := 4) α α * x α) * (minkowskiMat (d := 4) β β * x β) /
              lorentzInner x x)) * Λ.val β k =
          P * (Λ.val α k * minkowskiMat (d := 4) α β * Λ.val β k) -
            (2 * P / lorentzInner x x) *
              ((Λ.val α k * (minkowskiMat (d := 4) α α * x α)) *
                (Λ.val β k * (minkowskiMat (d := 4) β β * x β))) := fun α β => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hstep, hη k, hcol k, sq]
  rw [hdiag 2, hdiag 3, smoothHE_eq_exact_of_gt u x hx]
  have hη2 : minkowskiMat (d := 4) 2 2 = 1 := by simp [minkowskiMat, minkowskiDiag]
  have hη3 : minkowskiMat (d := 4) 3 3 = 1 := by simp [minkowskiMat, minkowskiDiag]
  rw [hη2, hη3, one_mul, one_mul]
  have hli_inv : lorentzInner x x - (((Λ⁻¹).val *ᵥ x) 2) ^ 2 - (((Λ⁻¹).val *ᵥ x) 3) ^ 2 =
      frameQ Λ x := by
    have h := lorentzInner_lorentz_inv_mulVec Λ x x
    have hexp : ∀ v : Fin 4 → ℝ, lorentzInner v v = -(v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      intro v
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      norm_num; ring
    rw [hexp ((Λ⁻¹).val *ᵥ x)] at h
    unfold frameQ
    linarith
  rw [← hli_inv]
  field_simp [hs_pos.ne', hr_pos.ne']
  ring

private theorem frameQ_plane_bounds (g : PoincareCover) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ (y : Fin 2 → ℝ) (c d : Fin 4),
      let Λ := sl2c_to_lorentz g.2
      let x := LinearizedAreaIdentity.poincareEdgeParam g s y
      |frameQ Λ x| ≤ C ∧ |pd c (frameQ Λ) x| ≤ C ∧ |pd c (pd d (frameQ Λ)) x| ≤ C := by
  let Λ := sl2c_to_lorentz g.2
  let M := (Λ⁻¹).val
  let b := M *ᵥ g.1
  have hQ_pd1 : ∀ (c : Fin 4) (x : Fin 4 → ℝ),
      pd c (frameQ Λ) x = -2 * (M *ᵥ x) 0 * M 0 c + 2 * (M *ᵥ x) 1 * M 1 c := by
    intro c x
    have hL : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ => (M *ᵥ z) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
          (Matrix.mulVecLin M).toContinuousLinearMap) x := fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        (Matrix.mulVecLin M).toContinuousLinearMap).hasFDerivAt
    have hpdM : ∀ i : Fin 4, pd c (fun z : Fin 4 → ℝ => (M *ᵥ z) i) x = M i c := fun i => by
      unfold pd
      rw [(hL i).fderiv]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h0 := (hL 0).differentiableAt
    have h1 := (hL 1).differentiableAt
    unfold frameQ
    have hfun : (fun z => -((M *ᵥ z) 0) ^ 2 + ((M *ᵥ z) 1) ^ 2) =
        fun z => (-1 : ℝ) * ((M *ᵥ z) 0 * (M *ᵥ z) 0) + ((M *ᵥ z) 1 * (M *ᵥ z) 1) := by
      funext z; ring
    rw [hfun, pd_add ((h0.fun_mul h0).const_mul (-1)) (h1.fun_mul h1) c,
      pd_const_mul (-1) (h0.fun_mul h0) c, pd_mul h0 h0 c, pd_mul h1 h1 c, hpdM 0, hpdM 1]
    ring
  have hQ_pd2 : ∀ (c d : Fin 4) (x : Fin 4 → ℝ),
      pd c (pd d (frameQ Λ)) x = -2 * M 0 c * M 0 d + 2 * M 1 c * M 1 d := by
    intro c d x
    have hfun : pd d (frameQ Λ) =
        fun z => (-2 * M 0 d) * (M *ᵥ z) 0 + (2 * M 1 d) * (M *ᵥ z) 1 := by
      funext z; rw [hQ_pd1 d z]; ring
    have hL : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ => (M *ᵥ z) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
          (Matrix.mulVecLin M).toContinuousLinearMap) x := fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        (Matrix.mulVecLin M).toContinuousLinearMap).hasFDerivAt
    have hpdM : ∀ i : Fin 4, pd c (fun z : Fin 4 → ℝ => (M *ᵥ z) i) x = M i c := fun i => by
      unfold pd
      rw [(hL i).fderiv]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hfun, pd_add ((hL 0).differentiableAt.const_mul _) ((hL 1).differentiableAt.const_mul _) c,
      pd_const_mul _ (hL 0).differentiableAt c, pd_const_mul _ (hL 1).differentiableAt c,
      hpdM 0, hpdM 1]
    ring
  let B := |s₀| + 1 + |b 0| + |b 1|
  let KM := ∑ i : Fin 4, ∑ j : Fin 4, |M i j|
  have hM_le : ∀ i j, |M i j| ≤ KM := fun i j =>
    (Finset.single_le_sum (f := fun j' => |M i j'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 4, |M i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨2 * B ^ 2 + 4 * B * KM + 4 * KM ^ 2, by positivity, fun s hs y c d => ?_⟩
  have hs_abs : |s| ≤ |s₀| + 1 := abs_le.mpr ⟨by linarith [hs.1, neg_abs_le s₀],
    by linarith [hs.2, le_abs_self s₀]⟩
  have hMx : M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y =
      LinearizedAreaIdentity.stdEdgeParam s y + b := by
    unfold LinearizedAreaIdentity.poincareEdgeParam lorentzAction
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lorentz_inv_mul' Λ, Matrix.one_mulVec]
  have hx0 : |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0| ≤ B := by
    rw [hMx]; change |s + b 0| ≤ B
    exact (abs_add_le s (b 0)).trans (by dsimp only [B]; linarith [abs_nonneg (b 1)])
  have hx1 : |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1| ≤ B := by
    rw [hMx]; change |s + b 1| ≤ B
    exact (abs_add_le s (b 1)).trans (by dsimp only [B]; linarith [abs_nonneg (b 0)])
  have hKM_nn : 0 ≤ KM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold frameQ
    calc |-((M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0) ^ 2 +
            ((M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1) ^ 2|
        ≤ |-((M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0) ^ 2| +
            |((M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1) ^ 2| := abs_add_le _ _
      _ = |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0| ^ 2 +
            |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1| ^ 2 := by
          rw [abs_neg, abs_pow, abs_pow]
      _ ≤ B ^ 2 + B ^ 2 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx0 2)
            (pow_le_pow_left₀ (abs_nonneg _) hx1 2)
      _ ≤ 2 * B ^ 2 + 4 * B * KM + 4 * KM ^ 2 := by
            linarith [mul_nonneg hB_nn hKM_nn, sq_nonneg KM]
  · rw [hQ_pd1 c]
    calc |-2 * (M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0 * M 0 c +
            2 * (M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1 * M 1 c|
        ≤ |-2 * (M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0 * M 0 c| +
            |2 * (M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1 * M 1 c| := abs_add_le _ _
      _ = 2 * |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 0| * |M 0 c| +
            2 * |(M *ᵥ LinearizedAreaIdentity.poincareEdgeParam g s y) 1| * |M 1 c| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * B * KM + 2 * B * KM := by
          gcongr
          · exact hM_le 0 c
          · exact hM_le 1 c
      _ ≤ 2 * B ^ 2 + 4 * B * KM + 4 * KM ^ 2 := by
            linarith [sq_nonneg B, sq_nonneg KM]
  · rw [hQ_pd2 c d]
    calc |-2 * M 0 c * M 0 d + 2 * M 1 c * M 1 d|
        ≤ |-2 * M 0 c * M 0 d| + |2 * M 1 c * M 1 d| := abs_add_le _ _
      _ = 2 * |M 0 c| * |M 0 d| + 2 * |M 1 c| * |M 1 d| := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * KM * KM + 2 * KM * KM := by
          gcongr
          · exact hM_le 0 c
          · exact hM_le 0 d
          · exact hM_le 1 c
          · exact hM_le 1 d
      _ ≤ 2 * B ^ 2 + 4 * B * KM + 4 * KM ^ 2 := by
            linarith [sq_nonneg B, mul_nonneg hB_nn hKM_nn]

private theorem smoothH0_add_pureGauge_eq_hExactUnit
    (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) (a b : Fin 4) :
    smoothH0 u x a b + LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) x a b =
      hExactUnit u x a b := by
  rw [smoothH0_eq_h0Unit_of_gt u x hx a b]
  have hpg_eq : LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) x a b =
      LinearizedAreaIdentity.pureGauge (rawUnitMassGauge u) x a b := by
    unfold LinearizedAreaIdentity.pureGauge pd
    simp only [Matrix.of_apply]
    rw [(smoothUnitMassGauge_eq_raw_near u x hx b).fderiv_eq,
      (smoothUnitMassGauge_eq_raw_near u x hx a).fderiv_eq]
  rw [hpg_eq]
  exact h0Unit_add_pureGauge_rawUnitMassGauge u x (by linarith) a b

private theorem smoothDipoleH0_add_pureGauge_eq_pd_hExactUnit
    (u x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) (c a b : Fin 4) :
    smoothDipoleH0 u c x a b + LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c) x a b =
      pd c (fun z => hExactUnit u z a b) x := by
  have hu_sm := fun k => contDiff_slice_of_temperate (smoothUnitMassGauge_pair_hasTemperateGrowth k) u
  have hpg_c : LinearizedAreaIdentity.pureGauge (smoothDipoleGauge u c) x a b =
      pd c (fun z => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) z a b) x := by
    unfold LinearizedAreaIdentity.pureGauge smoothDipoleGauge
    simp only [Matrix.of_apply]
    rw [pd_comm isOpen_univ (hu_sm b).contDiffOn (mem_univ x) a c,
      pd_comm isOpen_univ (hu_sm a).contDiffOn (mem_univ x) b c,
      ← pd_add (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hu_sm b).contDiffOn a) (mem_univ x))
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hu_sm a).contDiffOn b) (mem_univ x)) c]
  have hsmH0 : ContDiff ℝ ∞ (fun z => smoothH0 u z a b) :=
    contDiff_slice_of_temperate (smoothH0_pair_hasTemperateGrowth a b) u
  have hsmPG : ContDiff ℝ ∞ (fun z => LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) z a b) :=
    contDiffOn_univ.mp (smooth_pureGauge hu_sm a b)
  rw [hpg_c]
  unfold smoothDipoleH0
  rw [← pd_add (hsmH0.differentiable (by simp) x) (hsmPG.differentiable (by simp) x) c]
  have hev : (fun z => smoothH0 u z a b +
      LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) z a b) =ᶠ[𝓝 x]
      fun z => hExactUnit u z a b := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
    exact smoothH0_add_pureGauge_eq_hExactUnit u z hz a b
  unfold pd
  rw [hev.fderiv_eq]

private theorem exactPiece_entry_eq_gt (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) (a b : Fin 4) :
    (approxPerturbation m hm G f x +
        LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) x) a b =
      (∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x a b
        ∂(massShellMeasure m hm)) +
      ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p * pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z a b) x
        ∂(massShellMeasure m hm) := by
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  have hM_sm' := fun k => (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
    (smoothUnitMassGauge_pair_hasTemperateGrowth k)).1
  have hD_sm' := fun j k => (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
    (smoothDipoleGauge_pair_hasTemperateGrowth j.succ k)).1
  have hpd_g : ∀ (i k : Fin 4),
      pd i (fun z => convergentAreaGauge m hm G f z k) x =
        (∫ p, monopoleWeight m hm G f p *
          pd i (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z k) x
          ∂(massShellMeasure m hm)) +
        ∑ j : Fin 3, ∫ p, dipoleWeight m hm G f j p *
          pd i (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z k) x
          ∂(massShellMeasure m hm) := fun i k => by
    rw [funext fun z => convergentAreaGauge_eq_sum_integrals m hm G f z k,
      pd_add ((hM_sm' k).differentiable (by simp) x)
        (DifferentiableAt.fun_sum fun j _ => (hD_sm' j k).differentiable (by simp) x) i,
      pd_sum Finset.univ (fun j _ => (hD_sm' j k).differentiable (by simp) x) i,
      (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
        (smoothUnitMassGauge_pair_hasTemperateGrowth k)).2 i x]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
        (smoothDipoleGauge_pair_hasTemperateGrowth j.succ k)).2 i x
  have hM_int1 := integrable_weight_mul_temperate m hm hm_cont hm_dec
    (smoothH0_pair_hasTemperateGrowth a b) x
  have hM_int2 := integrable_weight_mul_temperate m hm hm_cont hm_dec
    (hasTemperateGrowth_pd_pair (smoothUnitMassGauge_pair_hasTemperateGrowth b) a) x
  have hM_int3 := integrable_weight_mul_temperate m hm hm_cont hm_dec
    (hasTemperateGrowth_pd_pair (smoothUnitMassGauge_pair_hasTemperateGrowth a) b) x
  have hM_comb : (∫ p, monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) x a b
        ∂(massShellMeasure m hm)) +
      ((∫ p, monopoleWeight m hm G f p *
        pd a (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z b) x
        ∂(massShellMeasure m hm)) +
       (∫ p, monopoleWeight m hm G f p *
        pd b (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z a) x
        ∂(massShellMeasure m hm))) =
      ∫ p, monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x a b
        ∂(massShellMeasure m hm) := by
    have h23 : Integrable (fun p : PauliJordan.Momentum =>
        monopoleWeight m hm G f p *
          pd a (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z b) x +
        monopoleWeight m hm G f p *
          pd b (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z a) x)
        (massShellMeasure m hm) := hM_int2.add hM_int3
    rw [← integral_add hM_int2 hM_int3, ← integral_add hM_int1 h23]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hpt := smoothH0_add_pureGauge_eq_hExactUnit (modeVelocity4 m hm p) x hx a b
    unfold LinearizedAreaIdentity.pureGauge at hpt
    simp only [Matrix.of_apply] at hpt
    dsimp only
    rw [← hpt]; ring
  have hD_comb : ∀ j : Fin 3,
      (∫ p, dipoleWeight m hm G f j p * smoothDipoleH0 (modeVelocity4 m hm p) j.succ x a b
        ∂(massShellMeasure m hm)) +
      ((∫ p, dipoleWeight m hm G f j p *
        pd a (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z b) x
        ∂(massShellMeasure m hm)) +
       (∫ p, dipoleWeight m hm G f j p *
        pd b (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z a) x
        ∂(massShellMeasure m hm))) =
      ∫ p, dipoleWeight m hm G f j p *
        pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z a b) x
        ∂(massShellMeasure m hm) := fun j => by
    have h1 : Integrable (fun p => dipoleWeight m hm G f j p *
        smoothDipoleH0 (modeVelocity4 m hm p) j.succ x a b) (massShellMeasure m hm) :=
      integrable_weight_mul_temperate m hm (hd_cont j) (hd_dec j)
        (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b) j.succ) x
    have h2 := integrable_weight_mul_temperate m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair (smoothDipoleGauge_pair_hasTemperateGrowth j.succ b) a) x
    have h3 := integrable_weight_mul_temperate m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a) b) x
    have h23 : Integrable (fun p : PauliJordan.Momentum =>
        dipoleWeight m hm G f j p *
          pd a (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z b) x +
        dipoleWeight m hm G f j p *
          pd b (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z a) x)
        (massShellMeasure m hm) := h2.add h3
    rw [← integral_add h2 h3, ← integral_add h1 h23]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hpt := smoothDipoleH0_add_pureGauge_eq_pd_hExactUnit
      (modeVelocity4 m hm p) x hx j.succ a b
    unfold LinearizedAreaIdentity.pureGauge at hpt
    simp only [Matrix.of_apply] at hpt
    dsimp only
    rw [← hpt]; ring
  change (monopoleApprox m hm G f x a b + dipoleApprox m hm G f x a b) +
    (pd a (fun z => convergentAreaGauge m hm G f z b) x +
      pd b (fun z => convergentAreaGauge m hm G f z a) x) = _
  rw [hpd_g a b, hpd_g b a]
  unfold monopoleApprox dipoleApprox
  simp only [Matrix.of_apply]
  calc _ = ((∫ p, monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) x a b
          ∂(massShellMeasure m hm)) +
        ((∫ p, monopoleWeight m hm G f p *
          pd a (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z b) x
          ∂(massShellMeasure m hm)) +
         (∫ p, monopoleWeight m hm G f p *
          pd b (fun z => smoothUnitMassGauge (modeVelocity4 m hm p) z a) x
          ∂(massShellMeasure m hm)))) +
        ∑ j : Fin 3, ((∫ p, dipoleWeight m hm G f j p *
          smoothDipoleH0 (modeVelocity4 m hm p) j.succ x a b ∂(massShellMeasure m hm)) +
        ((∫ p, dipoleWeight m hm G f j p *
          pd a (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z b) x
          ∂(massShellMeasure m hm)) +
         (∫ p, dipoleWeight m hm G f j p *
          pd b (fun z => smoothDipoleGauge (modeVelocity4 m hm p) j.succ z a) x
          ∂(massShellMeasure m hm)))) := by
        simp_rw [Finset.sum_add_distrib]; ring
    _ = _ := by rw [hM_comb]; congr 1; exact Finset.sum_congr rfl fun j _ => hD_comb j

private theorem frameQ_smooth (Λ : RestrictedLorentzGroup) : ContDiff ℝ ∞ (frameQ Λ) := by
  unfold frameQ
  have hM0 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => ((Λ⁻¹).val *ᵥ z) 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
      (Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap).contDiff
  have hM1 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => ((Λ⁻¹).val *ᵥ z) 1) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).comp
      (Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap).contDiff
  exact (hM0.pow 2).neg.add (hM1.pow 2)

private theorem tr23_matrix_eq_sum (Λ : RestrictedLorentzGroup) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Λ.valᵀ * M * Λ.val) 2 2 + (Λ.valᵀ * M * Λ.val) 3 3 =
      ∑ α : Fin 4, ∑ β : Fin 4, (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) * M α β := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  conv_lhs => arg 2; ext k; rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

private theorem tr23_pd_hExactUnit_eq (Λ : RestrictedLorentzGroup) (u x : Fin 4 → ℝ)
    (hx : 2 < lorentzInner x x) (c : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) * pd c (fun z => hExactUnit u z α β) x =
      pd c (frameQ Λ) x * smoothHE u x + frameQ Λ x * pd c (fun z => smoothHE u z) x := by
  let c₂₃ : Fin 4 → Fin 4 → ℝ := fun α β => Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3
  have hdiff_E : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => hExactUnit u z α β) x := fun α β => by
    have hu_sm := fun k => contDiff_slice_of_temperate (smoothUnitMassGauge_pair_hasTemperateGrowth k) u
    have hsum_d : DifferentiableAt ℝ (fun z => smoothH0 u z α β +
        LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) z α β) x :=
      ((contDiff_slice_of_temperate (smoothH0_pair_hasTemperateGrowth α β) u).differentiable
        (by simp) x).add ((smooth_pureGauge hu_sm).apply_differentiableAt isOpen_univ (mem_univ x) α β)
    have hev : (fun z => hExactUnit u z α β) =ᶠ[𝓝 x]
        fun z => smoothH0 u z α β + LinearizedAreaIdentity.pureGauge (smoothUnitMassGauge u) z α β := by
      filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
      exact (smoothH0_add_pureGauge_eq_hExactUnit u z hz α β).symm
    exact hsum_d.congr_of_eventuallyEq hev
  have hpd_s : ∑ α : Fin 4, ∑ β : Fin 4, c₂₃ α β * pd c (fun z => hExactUnit u z α β) x =
      pd c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, c₂₃ α β * hExactUnit u z α β) x := by
    have h1 : ∀ α β, c₂₃ α β * pd c (fun z => hExactUnit u z α β) x =
        pd c (fun z => c₂₃ α β * hExactUnit u z α β) x :=
      fun α β => (pd_const_mul (c₂₃ α β) (hdiff_E α β) c).symm
    simp_rw [h1]
    have h2 : ∀ α, ∑ β : Fin 4, pd c (fun z => c₂₃ α β * hExactUnit u z α β) x =
        pd c (fun z => ∑ β : Fin 4, c₂₃ α β * hExactUnit u z α β) x := fun α =>
      (pd_sum Finset.univ (fun β _ => (hdiff_E α β).const_mul _) c).symm
    simp_rw [h2]
    exact (pd_sum Finset.univ
      (fun α _ => DifferentiableAt.fun_sum fun β _ => (hdiff_E α β).const_mul _) c).symm
  change ∑ α : Fin 4, ∑ β : Fin 4, c₂₃ α β * pd c (fun z => hExactUnit u z α β) x = _
  rw [hpd_s]
  have hev_tr : (fun z => ∑ α : Fin 4, ∑ β : Fin 4, c₂₃ α β * hExactUnit u z α β) =ᶠ[𝓝 x]
      fun z => frameQ Λ z * smoothHE u z := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
    have htr := tr23_matrix_eq_sum Λ (Matrix.of (hExactUnit u z))
    simp only [Matrix.of_apply] at htr
    rw [← htr]
    exact tr23_pullback_hExactUnit_eq Λ u z hz
  have hQ_d : DifferentiableAt ℝ (frameQ Λ) x := (frameQ_smooth Λ).differentiable (by simp) x
  have hHE_d : DifferentiableAt ℝ (fun z => smoothHE u z) x :=
    (contDiff_slice_of_temperate smoothHE_pair_hasTemperateGrowth u).differentiable (by simp) x
  have hfeq : pd c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, c₂₃ α β * hExactUnit u z α β) x =
      pd c (fun z => frameQ Λ z * smoothHE u z) x := by
    unfold pd; rw [hev_tr.fderiv_eq]
  rw [hfeq, pd_mul hQ_d hHE_d c]

private theorem tr23_monopole_integral_eq
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (Λ : RestrictedLorentzGroup)
    (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) :
    ∑ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
      (∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β
        ∂(massShellMeasure m hm)) =
      frameQ Λ x * ∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p * smoothHE (modeVelocity4 m hm p) x
        ∂(massShellMeasure m hm) := by
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hM_int_ab : ∀ α β : Fin 4, Integrable (fun p : PauliJordan.Momentum =>
      monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β)
      (massShellMeasure m hm) := fun α β => by
    have h1 := integrable_weight_mul_temperate m hm hm_cont hm_dec
      (smoothH0_pair_hasTemperateGrowth α β) x
    have h2 := integrable_weight_mul_temperate m hm hm_cont hm_dec
      (hasTemperateGrowth_pd_pair (smoothUnitMassGauge_pair_hasTemperateGrowth β) α) x
    have h3 := integrable_weight_mul_temperate m hm hm_cont hm_dec
      (hasTemperateGrowth_pd_pair (smoothUnitMassGauge_pair_hasTemperateGrowth α) β) x
    refine (h1.add (h2.add h3)).congr (Filter.Eventually.of_forall fun p => ?_)
    have hpt := smoothH0_add_pureGauge_eq_hExactUnit (modeVelocity4 m hm p) x hx α β
    unfold LinearizedAreaIdentity.pureGauge at hpt
    simp only [Matrix.of_apply] at hpt
    simp only [Pi.add_apply]
    rw [← hpt]; ring
  have h1 : ∀ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
      (∫ p, monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β
        ∂(massShellMeasure m hm)) =
      ∫ p, ∑ β : Fin 4,
        (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
        (monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β)
        ∂(massShellMeasure m hm) := fun α => by
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum Finset.univ fun β _ => (hM_int_ab α β).const_mul _).symm
  simp_rw [h1]
  rw [← integral_finsetSum Finset.univ fun α _ =>
    integrable_finsetSum Finset.univ fun β _ => (hM_int_ab α β).const_mul _]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hpt : ∑ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) * hExactUnit (modeVelocity4 m hm p) x α β =
      frameQ Λ x * smoothHE (modeVelocity4 m hm p) x := by
    have htr := tr23_matrix_eq_sum Λ (Matrix.of (hExactUnit (modeVelocity4 m hm p) x))
    simp only [Matrix.of_apply] at htr
    rw [← htr]
    exact tr23_pullback_hExactUnit_eq Λ (modeVelocity4 m hm p) x hx
  calc ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
        (monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β)
      = monopoleWeight m hm G f p *
          ∑ α : Fin 4, ∑ β : Fin 4,
            (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
            hExactUnit (modeVelocity4 m hm p) x α β := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    _ = frameQ Λ x * (monopoleWeight m hm G f p * smoothHE (modeVelocity4 m hm p) x) := by
        rw [hpt]; ring

private theorem tr23_dipole_integral_eq
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (Λ : RestrictedLorentzGroup)
    (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) (j : Fin 3) :
    ∑ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
      (∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p *
          pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x
        ∂(massShellMeasure m hm)) =
      pd j.succ (frameQ Λ) x * (∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p * smoothHE (modeVelocity4 m hm p) x ∂(massShellMeasure m hm)) +
      frameQ Λ x * (∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p * pd j.succ (fun z => smoothHE (modeVelocity4 m hm p) z) x
        ∂(massShellMeasure m hm)) := by
  have hd_cont : Continuous (dipoleWeight m hm G f j) := by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  have hD_int_ab : ∀ α β : Fin 4, Integrable (fun p : PauliJordan.Momentum =>
      dipoleWeight m hm G f j p *
        pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x)
      (massShellMeasure m hm) := fun α β => by
    have h1 := integrable_weight_mul_temperate m hm hd_cont hd_dec
      (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth α β) j.succ) x
    have h2 := integrable_weight_mul_temperate m hm hd_cont hd_dec
      (hasTemperateGrowth_pd_pair (smoothDipoleGauge_pair_hasTemperateGrowth j.succ β) α) x
    have h3 := integrable_weight_mul_temperate m hm hd_cont hd_dec
      (hasTemperateGrowth_pd_pair (smoothDipoleGauge_pair_hasTemperateGrowth j.succ α) β) x
    refine (h1.add (h2.add h3)).congr (Filter.Eventually.of_forall fun p => ?_)
    have hpt := smoothDipoleH0_add_pureGauge_eq_pd_hExactUnit
      (modeVelocity4 m hm p) x hx j.succ α β
    unfold LinearizedAreaIdentity.pureGauge smoothDipoleH0 at hpt
    simp only [Matrix.of_apply] at hpt
    simp only [Pi.add_apply]
    rw [← hpt]; ring
  have h1 : ∀ α : Fin 4, ∑ β : Fin 4,
      (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
      (∫ p, dipoleWeight m hm G f j p *
        pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x
        ∂(massShellMeasure m hm)) =
      ∫ p, ∑ β : Fin 4,
        (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
        (dipoleWeight m hm G f j p *
          pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x)
        ∂(massShellMeasure m hm) := fun α => by
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum Finset.univ fun β _ => (hD_int_ab α β).const_mul _).symm
  simp_rw [h1]
  rw [← integral_finsetSum Finset.univ fun α _ =>
    integrable_finsetSum Finset.univ fun β _ => (hD_int_ab α β).const_mul _]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_weight_mul_temperate m hm hd_cont hd_dec
      smoothHE_pair_hasTemperateGrowth x).const_mul _)
    ((integrable_weight_mul_temperate m hm hd_cont hd_dec
      (hasTemperateGrowth_pd_pair smoothHE_pair_hasTemperateGrowth j.succ) x).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hpt := tr23_pd_hExactUnit_eq Λ (modeVelocity4 m hm p) x hx j.succ
  dsimp only
  calc ∑ α : Fin 4, ∑ β : Fin 4,
        (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
        (dipoleWeight m hm G f j p *
          pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x)
      = dipoleWeight m hm G f j p *
          ∑ α : Fin 4, ∑ β : Fin 4,
            (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) *
            pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    _ = _ := by rw [hpt]; ring

private theorem tr23_pullback_exactPiece_eq_gt
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (Λ : RestrictedLorentzGroup)
    (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x) :
    let E : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
      approxPerturbation m hm G f z +
        LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) z
    (Λ.valᵀ * E x * Λ.val) 2 2 + (Λ.valᵀ * E x * Λ.val) 3 3 =
      frameQ Λ x * (∫ p : PauliJordan.Momentum,
        monopoleWeight m hm G f p * smoothHE (modeVelocity4 m hm p) x ∂(massShellMeasure m hm)) +
      ∑ j : Fin 3,
        (pd j.succ (frameQ Λ) x * (∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f j p * smoothHE (modeVelocity4 m hm p) x ∂(massShellMeasure m hm)) +
         frameQ Λ x * (∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f j p * pd j.succ (fun z => smoothHE (modeVelocity4 m hm p) z) x
          ∂(massShellMeasure m hm))) := by
  intro E
  rw [tr23_matrix_eq_sum Λ (E x)]
  have hE_int : ∀ α β : Fin 4, E x α β =
      (∫ p, monopoleWeight m hm G f p * hExactUnit (modeVelocity4 m hm p) x α β
        ∂(massShellMeasure m hm)) +
      ∑ j : Fin 3, ∫ p, dipoleWeight m hm G f j p *
        pd j.succ (fun z => hExactUnit (modeVelocity4 m hm p) z α β) x
        ∂(massShellMeasure m hm) := fun α β => exactPiece_entry_eq_gt m hm G f x hx α β
  simp_rw [hE_int, mul_add, Finset.sum_add_distrib]
  rw [tr23_monopole_integral_eq m hm G f Λ x hx]
  congr 1
  simp_rw [Finset.mul_sum]
  have hswap : ∀ F : Fin 4 → Fin 4 → Fin 3 → ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ j : Fin 3, F α β j =
      ∑ j : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, F α β j := fun F => by
    rw [Finset.sum_comm]
    trans ∑ β : Fin 4, ∑ j : Fin 3, ∑ α : Fin 4, F α β j
    · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => tr23_dipole_integral_eq m hm G f Λ x hx j

private theorem tr23_far_pd_bound
    (Λ : RestrictedLorentzGroup)
    (trE F_M : (Fin 4 → ℝ) → ℝ) (F_D0 F_D : Fin 3 → (Fin 4 → ℝ) → ℝ)
    (hFM_sm : ContDiff ℝ ∞ F_M) (hFD0_sm : ∀ j, ContDiff ℝ ∞ (F_D0 j))
    (hFD_eq : ∀ j, F_D j = pd j.succ (F_D0 j))
    (x : Fin 4 → ℝ) (hx : 2 < lorentzInner x x)
    (htrE_eq_gt : ∀ z : Fin 4 → ℝ, 2 < lorentzInner z z →
      trE z = frameQ Λ z * F_M z +
        ∑ j : Fin 3, (pd j.succ (frameQ Λ) z * F_D0 j z + frameQ Λ z * F_D j z))
    (CQ CM0 : ℝ) (CM1 : Fin 4 → ℝ) (CD0 : Fin 3 → ℝ) (CD1 CD2 : Fin 3 → Fin 4 → ℝ)
    (hCQ0 : 0 ≤ CQ) (D : ℝ)
    (hQ0 : |frameQ Λ x| ≤ CQ) (hQ1 : ∀ a, |pd a (frameQ Λ) x| ≤ CQ)
    (hQ2 : ∀ a b, |pd a (pd b (frameQ Λ)) x| ≤ CQ)
    (hFM0 : |F_M x| ≤ CM0 / D) (hFM1 : ∀ c, |pd c F_M x| ≤ CM1 c / D)
    (hFD0 : ∀ j, |F_D0 j x| ≤ CD0 j / D) (hFD1 : ∀ j c, |pd c (F_D0 j) x| ≤ CD1 j c / D)
    (hFD2 : ∀ j c, |pd c (F_D j) x| ≤ CD2 j c / D) (c : Fin 4) :
    |pd c trE x| ≤
      ((CQ * CM0 + CQ * CM1 c) +
        ∑ j : Fin 3, (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c)) / D := by
  have hQ_sm := frameQ_smooth Λ
  have hFD_sm : ∀ j, ContDiff ℝ ∞ (F_D j) := fun j => by
    rw [hFD_eq j]; exact contDiffOn_univ.mp (smooth_pd isOpen_univ (hFD0_sm j).contDiffOn _)
  have hQ1_sm : ∀ j : Fin 3, ContDiff ℝ ∞ (pd j.succ (frameQ Λ)) := fun j =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hQ_sm.contDiffOn j.succ)
  have hev : trE =ᶠ[𝓝 x] fun z => frameQ Λ z * F_M z +
      ∑ j : Fin 3, (pd j.succ (frameQ Λ) z * F_D0 j z + frameQ Λ z * F_D j z) := by
    filter_upwards [(isOpen_lorentzInner_gt 2).mem_nhds hx] with z hz
    exact htrE_eq_gt z hz
  have h1 : pd c trE x = pd c (fun z => frameQ Λ z * F_M z +
      ∑ j : Fin 3, (pd j.succ (frameQ Λ) z * F_D0 j z + frameQ Λ z * F_D j z)) x := by
    change fderiv ℝ trE x (Pi.single c 1) =
      fderiv ℝ (fun z => frameQ Λ z * F_M z +
        ∑ j : Fin 3, (pd j.succ (frameQ Λ) z * F_D0 j z + frameQ Λ z * F_D j z)) x (Pi.single c 1)
    rw [hev.fderiv_eq]
  have hpd_eq : pd c trE x =
      (pd c (frameQ Λ) x * F_M x + frameQ Λ x * pd c F_M x) +
      ∑ j : Fin 3,
        ((pd c (pd j.succ (frameQ Λ)) x * F_D0 j x + pd j.succ (frameQ Λ) x * pd c (F_D0 j) x) +
         (pd c (frameQ Λ) x * F_D j x + frameQ Λ x * pd c (F_D j) x)) := by
    rw [h1]
    have hQd := hQ_sm.differentiable (by simp) x
    have hFMd := hFM_sm.differentiable (by simp) x
    have hQ1d := fun j => (hQ1_sm j).differentiable (by simp) x
    have hFD0d := fun j => (hFD0_sm j).differentiable (by simp) x
    have hFDd := fun j => (hFD_sm j).differentiable (by simp) x
    rw [pd_add (hQd.fun_mul hFMd)
        (DifferentiableAt.fun_sum fun j _ =>
          ((hQ1d j).fun_mul (hFD0d j)).fun_add (hQd.fun_mul (hFDd j))) c,
      pd_mul hQd hFMd c,
      pd_sum Finset.univ (fun j _ =>
        ((hQ1d j).fun_mul (hFD0d j)).fun_add (hQd.fun_mul (hFDd j))) c]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_add ((hQ1d j).fun_mul (hFD0d j)) (hQd.fun_mul (hFDd j)) c,
      pd_mul (hQ1d j) (hFD0d j) c, pd_mul hQd (hFDd j) c]
  rw [hpd_eq]
  have hM_bd : |pd c (frameQ Λ) x * F_M x + frameQ Λ x * pd c F_M x| ≤
      (CQ * CM0 + CQ * CM1 c) / D := by
    have ha : |pd c (frameQ Λ) x * F_M x| ≤ CQ * CM0 / D := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul (hQ1 c) hFM0 (abs_nonneg _) hCQ0
    have hb : |frameQ Λ x * pd c F_M x| ≤ CQ * CM1 c / D := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul hQ0 (hFM1 c) (abs_nonneg _) hCQ0
    calc _ ≤ |pd c (frameQ Λ) x * F_M x| + |frameQ Λ x * pd c F_M x| := abs_add_le _ _
      _ ≤ CQ * CM0 / D + CQ * CM1 c / D := add_le_add ha hb
      _ = (CQ * CM0 + CQ * CM1 c) / D := by ring
  have hDj_bd : ∀ j : Fin 3,
      |(pd c (pd j.succ (frameQ Λ)) x * F_D0 j x + pd j.succ (frameQ Λ) x * pd c (F_D0 j) x) +
       (pd c (frameQ Λ) x * F_D j x + frameQ Λ x * pd c (F_D j) x)| ≤
      (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c) / D := fun j => by
    have h1a : |pd c (pd j.succ (frameQ Λ)) x * F_D0 j x| ≤ CQ * CD0 j / D := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul (hQ2 c j.succ) (hFD0 j) (abs_nonneg _) hCQ0
    have h2a : |pd j.succ (frameQ Λ) x * pd c (F_D0 j) x| ≤ CQ * CD1 j c / D := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul (hQ1 j.succ) (hFD1 j c) (abs_nonneg _) hCQ0
    have h3a : |pd c (frameQ Λ) x * F_D j x| ≤ CQ * CD1 j j.succ / D := by
      rw [hFD_eq j, abs_mul, mul_div_assoc]
      exact mul_le_mul (hQ1 c) (hFD1 j j.succ) (abs_nonneg _) hCQ0
    have h4a : |frameQ Λ x * pd c (F_D j) x| ≤ CQ * CD2 j c / D := by
      rw [abs_mul, mul_div_assoc]; exact mul_le_mul hQ0 (hFD2 j c) (abs_nonneg _) hCQ0
    calc |(pd c (pd j.succ (frameQ Λ)) x * F_D0 j x + pd j.succ (frameQ Λ) x * pd c (F_D0 j) x) +
            (pd c (frameQ Λ) x * F_D j x + frameQ Λ x * pd c (F_D j) x)|
        ≤ |pd c (pd j.succ (frameQ Λ)) x * F_D0 j x + pd j.succ (frameQ Λ) x * pd c (F_D0 j) x| +
          |pd c (frameQ Λ) x * F_D j x + frameQ Λ x * pd c (F_D j) x| := abs_add_le _ _
      _ ≤ (|pd c (pd j.succ (frameQ Λ)) x * F_D0 j x| + |pd j.succ (frameQ Λ) x * pd c (F_D0 j) x|) +
          (|pd c (frameQ Λ) x * F_D j x| + |frameQ Λ x * pd c (F_D j) x|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (CQ * CD0 j / D + CQ * CD1 j c / D) + (CQ * CD1 j j.succ / D + CQ * CD2 j c / D) :=
            add_le_add (add_le_add h1a h2a) (add_le_add h3a h4a)
      _ = (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c) / D := by ring
  calc _ ≤ |pd c (frameQ Λ) x * F_M x + frameQ Λ x * pd c F_M x| +
        ∑ j : Fin 3,
          |(pd c (pd j.succ (frameQ Λ)) x * F_D0 j x +
              pd j.succ (frameQ Λ) x * pd c (F_D0 j) x) +
           (pd c (frameQ Λ) x * F_D j x + frameQ Λ x * pd c (F_D j) x)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (CQ * CM0 + CQ * CM1 c) / D +
        ∑ j : Fin 3,
          (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c) / D :=
      add_le_add hM_bd (Finset.sum_le_sum fun j _ => hDj_bd j)
    _ = ((CQ * CM0 + CQ * CM1 c) +
        ∑ j : Fin 3, (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c)) / D := by
      rw [← Finset.sum_div]; ring

private theorem tr23_pullback_exactPiece_uniform_bounds
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (g : PoincareCover) (s₀ : ℝ) :
    let E : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
      approxPerturbation m hm G f x +
        LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f) x
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |LinearizedAreaIdentity.pullbackPerturbation g E
          (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g E
          (LinearizedAreaIdentity.stdEdgeParam s y) 3 3| ≤ C / (1 + ‖y‖) ^ 3 ∧
      |deriv (fun τ =>
        LinearizedAreaIdentity.pullbackPerturbation g E
            (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g E
            (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) s| ≤ C / (1 + ‖y‖) ^ 3 := by
  intro E
  let Λ := sl2c_to_lorentz g.2
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  have hE_sm : Smooth Set.univ E := by
    have hM_sm : Smooth Set.univ (monopoleApprox m hm G f) := fun a b =>
      (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
        (smoothH0_pair_hasTemperateGrowth a b)).1.contDiffOn
    have hD_sm : Smooth Set.univ (dipoleApprox m hm G f) := fun a b => by
      have heq : (fun x => dipoleApprox m hm G f x a b) = fun x =>
          ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
            dipoleWeight m hm G f j p *
              pd j.succ (fun z => smoothH0 (modeVelocity4 m hm p) z a b) x
            ∂(massShellMeasure m hm) := rfl
      rw [heq]
      exact (ContDiff.sum fun j _ =>
        (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
          (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b) j.succ)).1).contDiffOn
    have hξ_sm : ∀ a : Fin 4, ContDiff ℝ ∞ (fun z => convergentAreaGauge m hm G f z a) := fun a => by
      rw [funext fun z => convergentAreaGauge_eq_sum_integrals m hm G f z a]
      exact (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
        (smoothUnitMassGauge_pair_hasTemperateGrowth a)).1.add (ContDiff.sum fun j _ =>
          (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
            (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a)).1)
    exact (hM_sm.add hD_sm).add (smooth_pureGauge hξ_sm)
  let trE : (Fin 4 → ℝ) → ℝ := fun x =>
    (Λ.valᵀ * E x * Λ.val) 2 2 + (Λ.valᵀ * E x * Λ.val) 3 3
  have htrE_pb : ∀ τ y,
      LinearizedAreaIdentity.pullbackPerturbation g E
          (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g E
          (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3 =
        trE (LinearizedAreaIdentity.poincareEdgeParam g τ y) := fun _ _ => rfl
  have htrE_sm : ContDiff ℝ ∞ trE := by
    have heq : trE = fun x =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (Λ.val α 2 * Λ.val β 2 + Λ.val α 3 * Λ.val β 3) * E x α β := by
      funext x; dsimp only [trE]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      conv_lhs => arg 2; ext k; rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [heq]
    exact ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
      contDiff_const.mul (contDiffOn_univ.mp (hE_sm α β))
  let F_M : (Fin 4 → ℝ) → ℝ := fun x =>
    ∫ p : PauliJordan.Momentum,
      monopoleWeight m hm G f p * smoothHE (modeVelocity4 m hm p) x ∂(massShellMeasure m hm)
  let F_D : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j x =>
    ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p *
        pd j.succ (fun z => smoothHE (modeVelocity4 m hm p) z) x ∂(massShellMeasure m hm)
  let F_D0 : Fin 3 → (Fin 4 → ℝ) → ℝ := fun j x =>
    ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p * smoothHE (modeVelocity4 m hm p) x ∂(massShellMeasure m hm)
  have hFM_sm : ContDiff ℝ ∞ F_M :=
    (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec smoothHE_pair_hasTemperateGrowth).1
  have hFD0_sm : ∀ j, ContDiff ℝ ∞ (F_D0 j) := fun j =>
    (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      smoothHE_pair_hasTemperateGrowth).1
  have hFD_eq : ∀ j, F_D j = pd j.succ (F_D0 j) := fun j =>
    funext fun x => ((contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      smoothHE_pair_hasTemperateGrowth).2 j.succ x).symm
  have htrE_eq_gt : ∀ x : Fin 4 → ℝ, 2 < lorentzInner x x →
      trE x = frameQ Λ x * F_M x +
        ∑ j : Fin 3, (pd j.succ (frameQ Λ) x * F_D0 j x + frameQ Λ x * F_D j x) :=
    fun x hx => tr23_pullback_exactPiece_eq_gt m hm G f Λ x hx
  obtain ⟨R₀, C₁, hR₀4, hC₁1, hlow⟩ := poincareEdgeParam_lorentzInner_lower g s₀
  obtain ⟨CQ, hCQ0, hCQ⟩ := frameQ_plane_bounds g s₀
  obtain ⟨CM0, hCM0_nn, hCM0⟩ :=
    temperate_hom_integral_plane_decay m hm hm_cont hm_dec
      smoothHE_pair_hasTemperateGrowth smoothHE_hom g s₀
  have hM1 : ∀ c : Fin 4, ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |pd c F_M (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro c
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm hm_cont hm_dec
      (hasTemperateGrowth_pd_pair smoothHE_pair_hasTemperateGrowth c)
      (hom_inv_pow_pd smoothHE_pair_hasTemperateGrowth smoothHE_hom c) g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    rw [(contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
      smoothHE_pair_hasTemperateGrowth).2 c]
    exact (hC s hs y).trans (div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega)))
  have hD0_b : ∀ j : Fin 3, ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      |F_D0 j (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := fun j =>
    temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j)
      smoothHE_pair_hasTemperateGrowth smoothHE_hom g s₀
  have hD1_b : ∀ (j : Fin 3) (c : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd c (F_D0 j) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro j c
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair smoothHE_pair_hasTemperateGrowth c)
      (hom_inv_pow_pd smoothHE_pair_hasTemperateGrowth smoothHE_hom c) g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    rw [(contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      smoothHE_pair_hasTemperateGrowth).2 c]
    exact (hC s hs y).trans (div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega)))
  have hD2_b : ∀ (j : Fin 3) (c : Fin 4), ∃ C ≥ 0, ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y : Fin 2 → ℝ,
        |pd c (F_D j) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
    intro j c
    have hK1 := hasTemperateGrowth_pd_pair smoothHE_pair_hasTemperateGrowth j.succ
    have hhom1 := hom_inv_pow_pd smoothHE_pair_hasTemperateGrowth smoothHE_hom j.succ
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair hK1 c) (hom_inv_pow_pd hK1 hhom1 c) g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    rw [(contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hK1).2 c]
    exact (hC s hs y).trans (div_le_div_of_nonneg_left hC0 (by positivity)
      (pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega)))
  choose CM1 hCM10 hCM1 using hM1
  choose CD0 hCD00 hCD0 using hD0_b
  choose CD1 hCD10 hCD1 using hD1_b
  choose CD2 hCD20 hCD2 using hD2_b
  let K_s : ℝ := ∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c|
  have hKs_nn : 0 ≤ K_s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hderiv_trE : ∀ (s : ℝ) (y : Fin 2 → ℝ),
      deriv (fun τ => trE (LinearizedAreaIdentity.poincareEdgeParam g τ y)) s =
        ∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c *
          pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
    intro s y
    have hline : HasDerivAt (fun τ => LinearizedAreaIdentity.poincareEdgeParam g τ y)
        (LinearizedAreaIdentity.poincareNullDir g) s := by
      have hstd : HasDerivAt (fun τ => LinearizedAreaIdentity.stdEdgeParam τ y)
          LinearizedAreaIdentity.stdNullVec s := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
            hasDerivAt_id' s
        · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
            hasDerivAt_id' s
        · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
            hasDerivAt_const s (y 0)
        · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
            hasDerivAt_const s (y 1)
      exact ((Matrix.mulVecLin Λ.val).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        s hstd).add_const g.1
    have hd := (htrE_sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
    change deriv (trE ∘ fun τ => LinearizedAreaIdentity.poincareEdgeParam g τ y) s = _
    rw [hd.deriv]
    have hv : LinearizedAreaIdentity.poincareNullDir g =
        ∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c • Pi.single c (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]; rfl
  let K_comp_set : Set (ℝ × (Fin 2 → ℝ)) :=
    Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) R₀
  have hK_comp : IsCompact K_comp_set :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hparam_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      LinearizedAreaIdentity.poincareEdgeParam g p.1 p.2) := by
    have hstd : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
        LinearizedAreaIdentity.stdEdgeParam p.1 p.2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst
      · exact (continuous_apply 0).comp continuous_snd
      · exact (continuous_apply 1).comp continuous_snd
    exact ((Matrix.mulVecLin Λ.val).toContinuousLinearMap.continuous.comp hstd).add continuous_const
  have hbd_comp : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
      ‖y‖ ≤ R₀ →
      |trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ B ∧
      ∀ c : Fin 4, |pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ B := by
    have h0_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
        |trE (LinearizedAreaIdentity.poincareEdgeParam g p.1 p.2)|) :=
      (htrE_sm.continuous.comp hparam_cont).abs
    obtain ⟨B0, hB0⟩ := hK_comp.exists_bound_of_continuousOn h0_cont.continuousOn
    have h1_bd : ∀ c : Fin 4, ∃ Bc : ℝ, 0 ≤ Bc ∧ ∀ p ∈ K_comp_set,
        |pd c trE (LinearizedAreaIdentity.poincareEdgeParam g p.1 p.2)| ≤ Bc := fun c => by
      have hc : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
          |pd c trE (LinearizedAreaIdentity.poincareEdgeParam g p.1 p.2)|) :=
        (((contDiffOn_univ.mp (smooth_pd isOpen_univ htrE_sm.contDiffOn c)).continuous).comp
          hparam_cont).abs
      obtain ⟨Bc, hBc⟩ := hK_comp.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨max Bc 0, le_max_right _ _, fun p hp => by
        have h := hBc p hp
        rw [Real.norm_eq_abs, abs_abs] at h
        exact h.trans (le_max_left _ _)⟩
    choose Bc hBc0 hBc using h1_bd
    refine ⟨max B0 0 + ∑ c : Fin 4, Bc c,
      add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => hBc0 _),
      fun s hs y hy => ⟨?_, fun c => ?_⟩⟩
    · have hmem : (s, y) ∈ K_comp_set := ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
      have h := hB0 (s, y) hmem
      rw [Real.norm_eq_abs, abs_abs] at h
      have hsum : 0 ≤ ∑ c : Fin 4, Bc c := Finset.sum_nonneg fun _ _ => hBc0 _
      linarith [le_max_left B0 0]
    · have hmem : (s, y) ∈ K_comp_set := ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right]⟩
      have h := hBc c (s, y) hmem
      have hle : Bc c ≤ ∑ c' : Fin 4, Bc c' :=
        Finset.single_le_sum (fun _ _ => hBc0 _) (Finset.mem_univ c)
      linarith [le_max_right B0 0]
  obtain ⟨Bcomp, hBcomp0, hBcomp⟩ := hbd_comp
  let C_out0 : ℝ := CQ * CM0 + ∑ j : Fin 3, (CQ * CD0 j + CQ * CD1 j j.succ)
  let C_out1 : Fin 4 → ℝ := fun c =>
    (CQ * CM0 + CQ * CM1 c) +
      ∑ j : Fin 3, (CQ * CD0 j + CQ * CD1 j c + CQ * CD1 j j.succ + CQ * CD2 j c)
  have hCout0_nn : 0 ≤ C_out0 := by
    dsimp only [C_out0]
    exact add_nonneg (mul_nonneg hCQ0 hCM0_nn) (Finset.sum_nonneg fun j _ =>
      add_nonneg (mul_nonneg hCQ0 (hCD00 j)) (mul_nonneg hCQ0 (hCD10 j j.succ)))
  have hCout1_nn : ∀ c, 0 ≤ C_out1 c := fun c => by
    dsimp only [C_out1]
    exact add_nonneg (add_nonneg (mul_nonneg hCQ0 hCM0_nn) (mul_nonneg hCQ0 (hCM10 c)))
      (Finset.sum_nonneg fun j _ => add_nonneg
        (add_nonneg (add_nonneg (mul_nonneg hCQ0 (hCD00 j)) (mul_nonneg hCQ0 (hCD10 j c)))
          (mul_nonneg hCQ0 (hCD10 j j.succ)))
        (mul_nonneg hCQ0 (hCD20 j c)))
  let C_far : ℝ := max C_out0 (∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c| * C_out1 c)
  let C_near : ℝ := max (Bcomp * (1 + R₀) ^ 3) (K_s * Bcomp * (1 + R₀) ^ 3)
  refine ⟨max C_far C_near, le_trans (le_trans hCout0_nn (le_max_left _ _)) (le_max_left _ _),
    fun s hs y => ?_⟩
  simp_rw [htrE_pb]
  by_cases hy : ‖y‖ < R₀
  · have h1y3 : (1 + ‖y‖) ^ 3 ≤ (1 + R₀) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hcomp_s := hBcomp s hs y hy.le
    constructor
    · rw [le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ 3)]
      calc |trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| * (1 + ‖y‖) ^ 3
          ≤ Bcomp * (1 + R₀) ^ 3 := mul_le_mul hcomp_s.1 h1y3 (by positivity) hBcomp0
        _ ≤ C_near := le_max_left _ _
        _ ≤ max C_far C_near := le_max_right _ _
    · rw [hderiv_trE, le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ 3)]
      have hds : |∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c *
          pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ K_s * Bcomp := by
        calc |∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c *
                pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y)|
            ≤ ∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c *
                pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c| * Bcomp := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hcomp_s.2 c) (abs_nonneg _)
          _ = K_s * Bcomp := by rw [← Finset.sum_mul]
      calc |∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c *
              pd c trE (LinearizedAreaIdentity.poincareEdgeParam g s y)| * (1 + ‖y‖) ^ 3
          ≤ (K_s * Bcomp) * (1 + R₀) ^ 3 :=
            mul_le_mul hds h1y3 (by positivity) (mul_nonneg hKs_nn hBcomp0)
        _ ≤ C_near := le_max_right _ _
        _ ≤ max C_far C_near := le_max_right _ _
  · push Not at hy
    set x := LinearizedAreaIdentity.poincareEdgeParam g s y
    have hx_gt2 : 2 < lorentzInner x x := lt_trans (by norm_num) ((hlow s hs y).2 hy).2
    constructor
    · rw [htrE_eq_gt x hx_gt2]
      have h1 : |frameQ Λ x * F_M x| ≤ CQ * CM0 / (1 + ‖y‖) ^ 3 := by
        rw [abs_mul, mul_div_assoc]
        exact mul_le_mul (hCQ s hs y 0 0).1 (hCM0 s hs y) (abs_nonneg _) hCQ0
      have h2 : ∀ j : Fin 3, |pd j.succ (frameQ Λ) x * F_D0 j x + frameQ Λ x * F_D j x| ≤
          (CQ * CD0 j + CQ * CD1 j j.succ) / (1 + ‖y‖) ^ 3 := fun j => by
        rw [hFD_eq j]
        have ha : |pd j.succ (frameQ Λ) x * F_D0 j x| ≤ CQ * CD0 j / (1 + ‖y‖) ^ 3 := by
          rw [abs_mul, mul_div_assoc]
          exact mul_le_mul (hCQ s hs y j.succ 0).2.1 (hCD0 j s hs y) (abs_nonneg _) hCQ0
        have hb : |frameQ Λ x * pd j.succ (F_D0 j) x| ≤ CQ * CD1 j j.succ / (1 + ‖y‖) ^ 3 := by
          rw [abs_mul, mul_div_assoc]
          exact mul_le_mul (hCQ s hs y 0 0).1 (hCD1 j j.succ s hs y) (abs_nonneg _) hCQ0
        calc |pd j.succ (frameQ Λ) x * F_D0 j x + frameQ Λ x * pd j.succ (F_D0 j) x|
            ≤ |pd j.succ (frameQ Λ) x * F_D0 j x| + |frameQ Λ x * pd j.succ (F_D0 j) x| :=
              abs_add_le _ _
          _ ≤ CQ * CD0 j / (1 + ‖y‖) ^ 3 + CQ * CD1 j j.succ / (1 + ‖y‖) ^ 3 := add_le_add ha hb
          _ = (CQ * CD0 j + CQ * CD1 j j.succ) / (1 + ‖y‖) ^ 3 := by ring
      calc |frameQ Λ x * F_M x +
              ∑ j : Fin 3, (pd j.succ (frameQ Λ) x * F_D0 j x + frameQ Λ x * F_D j x)|
          ≤ |frameQ Λ x * F_M x| +
              ∑ j : Fin 3, |pd j.succ (frameQ Λ) x * F_D0 j x + frameQ Λ x * F_D j x| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ CQ * CM0 / (1 + ‖y‖) ^ 3 +
              ∑ j : Fin 3, (CQ * CD0 j + CQ * CD1 j j.succ) / (1 + ‖y‖) ^ 3 :=
            add_le_add h1 (Finset.sum_le_sum fun j _ => h2 j)
        _ = C_out0 / (1 + ‖y‖) ^ 3 := by rw [← Finset.sum_div]; dsimp only [C_out0]; ring
        _ ≤ max C_far C_near / (1 + ‖y‖) ^ 3 :=
            div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
    · rw [hderiv_trE]
      have hpd_trE : ∀ c : Fin 4, |pd c trE x| ≤ C_out1 c / (1 + ‖y‖) ^ 3 := fun c =>
        tr23_far_pd_bound Λ trE F_M F_D0 F_D hFM_sm hFD0_sm hFD_eq x hx_gt2 htrE_eq_gt
          CQ CM0 CM1 CD0 CD1 CD2 hCQ0 ((1 + ‖y‖) ^ 3)
          (hCQ s hs y 0 0).1 (fun a => (hCQ s hs y a 0).2.1) (fun a b => (hCQ s hs y a b).2.2)
          (hCM0 s hs y) (fun a => hCM1 a s hs y) (fun j => hCD0 j s hs y)
          (fun j a => hCD1 j a s hs y) (fun j a => hCD2 j a s hs y) c
      calc |∑ c : Fin 4, LinearizedAreaIdentity.poincareNullDir g c * pd c trE x|
          ≤ ∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c * pd c trE x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 4,
              |LinearizedAreaIdentity.poincareNullDir g c| * (C_out1 c / (1 + ‖y‖) ^ 3) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hpd_trE c) (abs_nonneg _)
        _ = (∑ c : Fin 4, |LinearizedAreaIdentity.poincareNullDir g c| * C_out1 c) /
              (1 + ‖y‖) ^ 3 := by
            simp_rw [← mul_div_assoc]; rw [← Finset.sum_div]
        _ ≤ max C_far C_near / (1 + ‖y‖) ^ 3 :=
            div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)

end PrivateScalingAndExactBounds

section PrivatePoincareApproxShift

private theorem minkowskiMat_sq_eq_one' :
    minkowskiMat (d := 4) * minkowskiMat (d := 4) = 1 := by
  rw [minkowskiMat_eq_minkowskiMetric']
  exact minkowskiMetric_sq_eq_one

private theorem lorentz_transpose_mul_minkowskiMat' (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * minkowskiMat (d := 4) = minkowskiMat (d := 4) * (Λ⁻¹).val := by
  calc Λ.valᵀ * minkowskiMat (d := 4)
      = Λ.valᵀ * minkowskiMat (d := 4) * (Λ.val * (Λ⁻¹).val) := by
        rw [lorentz_mul_inv' Λ, Matrix.mul_one]
    _ = (Λ.valᵀ * minkowskiMat (d := 4) * Λ.val) * (Λ⁻¹).val := by
        simp only [Matrix.mul_assoc]
    _ = minkowskiMat (d := 4) * (Λ⁻¹).val := by
        rw [lorentz_transpose_mul_minkowskiMat_mul' Λ]

private theorem lorentz_inv_transpose_mul_transpose' (Λ : RestrictedLorentzGroup) :
    (Λ⁻¹).valᵀ * Λ.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, lorentz_mul_inv' Λ, Matrix.transpose_one]

private theorem transposeLorentz_inv_mul (Λ : RestrictedLorentzGroup) :
    MassShellLorentz.transposeLorentz Λ⁻¹ * MassShellLorentz.transposeLorentz Λ = 1 := by
  apply Subtype.ext
  change (Λ⁻¹).valᵀ * Λ.valᵀ = 1
  exact lorentz_inv_transpose_mul_transpose' Λ

private theorem massShellEmbed_shellMap' (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : PauliJordan.Momentum) :
    massShellEmbed m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) =
      WithLp.toLp 2 (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) := by
  rw [PauliJordan.massShellEmbed_eq_shell m hm,
    MassShellLorentz.shell_shellMap m hm (MassShellLorentz.transposeLorentz Λ) p]
  rfl

private theorem waveMomentum4_shellMap' (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : PauliJordan.Momentum) :
    LinearizedEinsteinExistence.waveMomentum4 m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) =
      Λ.valᵀ *ᵥ LinearizedEinsteinExistence.waveMomentum4 m hm p := by
  ext μ
  unfold LinearizedEinsteinExistence.waveMomentum4
  rw [massShellEmbed_shellMap' m hm Λ p]
  change 2 * Real.pi * (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ =
    (Λ.valᵀ *ᵥ fun ν => 2 * Real.pi * massShellEmbed m hm p ν) μ
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

private theorem modeVelocity4_continuous (m : ℝ) (hm : 0 < m) :
    Continuous (modeVelocity4 m hm) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (onShellEnergy_contDiff m hm).continuous.div_const m
  · exact ((EuclideanSpace.proj (0 : Fin 3)).continuous.neg).div_const m
  · exact ((EuclideanSpace.proj (1 : Fin 3)).continuous.neg).div_const m
  · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.neg).div_const m

private theorem lorentz_inv_mulVec_norm_le (Λ : RestrictedLorentzGroup) (u : Fin 4 → ℝ) :
    ‖(Λ⁻¹).val *ᵥ u‖ ≤ (∑ i : Fin 4, ∑ j : Fin 4, |(Λ⁻¹).val i j|) * ‖u‖ := by
  set K : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |(Λ⁻¹).val i j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg u))).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have hrow : ∑ j : Fin 4, |(Λ⁻¹).val i j| ≤ K :=
    Finset.single_le_sum (f := fun i' => ∑ j : Fin 4, |(Λ⁻¹).val i' j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  calc |((Λ⁻¹).val *ᵥ u) i| = |∑ j : Fin 4, (Λ⁻¹).val i j * u j| := rfl
    _ ≤ ∑ j : Fin 4, |(Λ⁻¹).val i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, |(Λ⁻¹).val i j| * ‖u‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j) (abs_nonneg _)
    _ = (∑ j : Fin 4, |(Λ⁻¹).val i j|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg u)

private theorem modeVelocity4_eq_smul_minkowski (m : ℝ) (hm : 0 < m)
    (p : PauliJordan.Momentum) :
    modeVelocity4 m hm p =
      (-(1 / (2 * Real.pi * m))) •
        (minkowskiMat (d := 4) *ᵥ LinearizedEinsteinExistence.waveMomentum4 m hm p) := by
  ext μ
  have hpi : (2 * Real.pi * m) ≠ 0 := by positivity
  have h0 : LinearizedEinsteinExistence.waveMomentum4 m hm p 0 =
      2 * Real.pi * onShellEnergy m hm p := rfl
  have h1 : LinearizedEinsteinExistence.waveMomentum4 m hm p 1 = 2 * Real.pi * p 0 := rfl
  have h2 : LinearizedEinsteinExistence.waveMomentum4 m hm p 2 = 2 * Real.pi * p 1 := rfl
  have h3 : LinearizedEinsteinExistence.waveMomentum4 m hm p 3 = 2 * Real.pi * p 2 := rfl
  fin_cases μ <;>
    simp only [modeVelocity4, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [h0]; norm_num; field_simp [hpi, hm.ne']
  · rw [h1]; norm_num; field_simp [hpi, hm.ne']
  · rw [h2]; norm_num; field_simp [hpi, hm.ne']
  · rw [h3]; norm_num; field_simp [hpi, hm.ne']

private theorem modeVelocity4_shellMap (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) (p : PauliJordan.Momentum) :
    modeVelocity4 m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) =
      (Λ⁻¹).val *ᵥ modeVelocity4 m hm p := by
  rw [modeVelocity4_eq_smul_minkowski m hm, modeVelocity4_eq_smul_minkowski m hm,
    waveMomentum4_shellMap' m hm Λ p, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 1
  have hmat : minkowskiMat (d := 4) * Λ.valᵀ = (Λ⁻¹).val * minkowskiMat (d := 4) := by
    calc minkowskiMat (d := 4) * Λ.valᵀ
        = minkowskiMat (d := 4) * Λ.valᵀ * (minkowskiMat (d := 4) * minkowskiMat (d := 4)) := by
          rw [minkowskiMat_sq_eq_one', Matrix.mul_one]
      _ = minkowskiMat (d := 4) * (Λ.valᵀ * minkowskiMat (d := 4)) * minkowskiMat (d := 4) := by
          simp only [Matrix.mul_assoc]
      _ = (minkowskiMat (d := 4) * minkowskiMat (d := 4)) * (Λ⁻¹).val *
            minkowskiMat (d := 4) := by
          rw [lorentz_transpose_mul_minkowskiMat' Λ]; simp only [Matrix.mul_assoc]
      _ = (Λ⁻¹).val * minkowskiMat (d := 4) := by rw [minkowskiMat_sq_eq_one', Matrix.one_mul]
  rw [hmat]

private theorem smoothH0_lorentz_covariant (Λ : RestrictedLorentzGroup)
    (u z : Fin 4 → ℝ) (a b : Fin 4) :
    (Λ.valᵀ * Matrix.of (smoothH0 u (Λ.val *ᵥ z)) * Λ.val) a b =
      smoothH0 ((Λ⁻¹).val *ᵥ u) z a b := by
  have hs : lorentzInner (Λ.val *ᵥ z) (Λ.val *ᵥ z) = lorentzInner z z :=
    lorentzInner_lorentz_mulVec Λ z z
  have hτ : lorentzInner (Λ.val *ᵥ z) u = lorentzInner z ((Λ⁻¹).val *ᵥ u) := by
    rw [← lorentzInner_lorentz_inv_mulVec Λ, Matrix.mulVec_mulVec, lorentz_inv_mul' Λ,
      Matrix.one_mulVec]
  have hcol : ∀ k : Fin 4,
      ∑ α : Fin 4, Λ.val α k * (minkowskiMat (d := 4) α α * u α) =
        minkowskiMat (d := 4) k k * ((Λ⁻¹).val *ᵥ u) k := fun k => by
    have h1 : ∑ α : Fin 4, Λ.val α k * (minkowskiMat (d := 4) α α * u α) =
        ((Λ.valᵀ * minkowskiMat (d := 4)) *ᵥ u) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
      norm_num
    rw [h1, lorentz_transpose_mul_minkowskiMat' Λ, ← Matrix.mulVec_mulVec]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, minkowskiMat, minkowskiDiag]
  have hη : ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * minkowskiMat (d := 4) α β * Λ.val β b =
      minkowskiMat (d := 4) a b := by
    have h := congrFun (congrFun (lorentz_transpose_mul_minkowskiMat_mul' Λ) a) b
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  set S : ℝ := cutoff1 (lorentzInner z z) * (2 * invSqrtSafe (lorentzInner z z) *
    invSqrt1Sq (lorentzInner z ((Λ⁻¹).val *ᵥ u) * invSqrtSafe (lorentzInner z z)))
  have hexp : (Λ.valᵀ * Matrix.of (smoothH0 u (Λ.val *ᵥ z)) * Λ.val) a b =
      ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * smoothH0 u (Λ.val *ᵥ z) α β * Λ.val β b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  have hterm : ∀ α β : Fin 4,
      Λ.val α a * smoothH0 u (Λ.val *ᵥ z) α β * Λ.val β b =
      S * (Λ.val α a * minkowskiMat (d := 4) α β * Λ.val β b +
        2 * (Λ.val α a * (minkowskiMat (d := 4) α α * u α)) *
            (Λ.val β b * (minkowskiMat (d := 4) β β * u β))) := fun α β => by
    unfold smoothH0; rw [hs, hτ]; dsimp only [S]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have houter : ∑ α : Fin 4, ∑ β : Fin 4,
      2 * (Λ.val α a * (minkowskiMat (d := 4) α α * u α)) *
          (Λ.val β b * (minkowskiMat (d := 4) β β * u β)) =
      2 * (∑ α : Fin 4, Λ.val α a * (minkowskiMat (d := 4) α α * u α)) *
          (∑ β : Fin 4, Λ.val β b * (minkowskiMat (d := 4) β β * u β)) := by
    calc ∑ α : Fin 4, ∑ β : Fin 4,
          2 * (Λ.val α a * (minkowskiMat (d := 4) α α * u α)) *
              (Λ.val β b * (minkowskiMat (d := 4) β β * u β))
        = ∑ α : Fin 4, (2 * (Λ.val α a * (minkowskiMat (d := 4) α α * u α))) *
            ∑ β : Fin 4, Λ.val β b * (minkowskiMat (d := 4) β β * u β) :=
          Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ α : Fin 4, 2 * (Λ.val α a * (minkowskiMat (d := 4) α α * u α))) *
            ∑ β : Fin 4, Λ.val β b * (minkowskiMat (d := 4) β β * u β) :=
          (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ α : Fin 4, Λ.val α a * (minkowskiMat (d := 4) α α * u α)) *
            ∑ β : Fin 4, Λ.val β b * (minkowskiMat (d := 4) β β * u β) := by
          congr 1; rw [← Finset.mul_sum]
  rw [hη, houter, hcol a, hcol b]
  unfold smoothH0; dsimp only [S]; ring

private theorem smoothH0_static_along_modeVelocity (m : ℝ) (hm : 0 < m)
    (p : PauliJordan.Momentum) (z : Fin 4 → ℝ) (hz : 2 < lorentzInner z z) (a b : Fin 4) :
    pd 0 (fun w => smoothH0 (modeVelocity4 m hm p) w a b) z =
      ∑ j : Fin 3, (p j / onShellEnergy m hm p) *
        pd j.succ (fun w => smoothH0 (modeVelocity4 m hm p) w a b) z := by
  set u := modeVelocity4 m hm p
  have huu : lorentzInner u u = -1 := modeVelocity4_lorentzInner m hm p
  have hconst_r : ∀ t : ℝ,
      lorentzInner (z + t • u) (z + t • u) + lorentzInner (z + t • u) u ^ 2 =
        lorentzInner z z + lorentzInner z u ^ 2 := fun t => by
    have h1 : lorentzInner (z + t • u) (z + t • u) =
        lorentzInner z z + 2 * t * lorentzInner z u + t ^ 2 * lorentzInner u u := by
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
    have h2 : lorentzInner (z + t • u) u = lorentzInner z u + t * lorentzInner u u := by
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
    rw [h1, h2, huu]; ring
  have hcont_l : Continuous (fun t : ℝ => z + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun t : ℝ => smoothH0 u (z + t • u) a b) =ᶠ[𝓝 (0 : ℝ)]
      fun _ => smoothH0 u z a b := by
    have hopen : IsOpen {t : ℝ | 2 < lorentzInner (z + t • u) (z + t • u)} :=
      (isOpen_lorentzInner_gt 2).preimage hcont_l
    have hmem : (0 : ℝ) ∈ {t : ℝ | 2 < lorentzInner (z + t • u) (z + t • u)} := by
      simpa using hz
    filter_upwards [hopen.mem_nhds hmem] with t ht
    rw [smoothH0_eq_h0Unit_of_gt u (z + t • u) ht a b, smoothH0_eq_h0Unit_of_gt u z hz a b]
    unfold h0Unit
    rw [hconst_r t]
  have hd0 : HasDerivAt (fun t : ℝ => smoothH0 u (z + t • u) a b) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (smoothH0 u z a b)).congr_of_eventuallyEq hev
  have hsm : ContDiff ℝ ∞ (fun w => smoothH0 u w a b) :=
    contDiff_slice_of_temperate (smoothH0_pair_hasTemperateGrowth a b) u
  have hline : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u |>.const_add z
  have hd1 := (hsm.differentiable (by simp) (z + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hd1
  have hzero : fderiv ℝ (fun w => smoothH0 u w a b) z u = 0 := hd1.unique hd0
  have hu_exp : u = ∑ μ : Fin 4, u μ • Pi.single μ (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ μ : Fin 4, u μ * pd μ (fun w => smoothH0 u w a b) z = 0 := by
    rw [← hzero]
    conv_rhs => arg 2; rw [hu_exp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
  rw [Fin.sum_univ_four] at hsum
  rw [Fin.sum_univ_three]
  have hu0 : u 0 = onShellEnergy m hm p / m := rfl
  have hu1 : u 1 = -(p 0) / m := rfl
  have hu2 : u 2 = -(p 1) / m := rfl
  have hu3 : u 3 = -(p 2) / m := rfl
  rw [hu0, hu1, hu2, hu3] at hsum
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hs0, hs1, hs2]
  have hω_ne : onShellEnergy m hm p ≠ 0 := (onShellEnergy_pos m hm p).ne'
  field_simp [hm.ne', hω_ne] at hsum ⊢
  linarith

private theorem massShellRestrictionFn_poincareInv_shellMap' (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (poincareActTestFn g⁻¹ f)
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) p) =
      Complex.exp (((-(∑ μ : Fin 4, g.1 μ * LinearizedEinsteinExistence.waveMomentum4 m hm p μ)
          : ℝ) : ℂ) * Complex.I) *
        massShellRestrictionFn m hm f p := by
  let Λ := sl2c_to_lorentz g.2
  let p' := MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p
  have hF (q : SchwartzSpace4) (z : EuclideanSpace ℝ (Fin 4)) :
      FourierTransform.fourierInv (toComplexSchwartz q) z =
        FourierTransform.fourierInv (fun y => (q y : ℂ)) z :=
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz q)) z
  have hginv1 : (g⁻¹).1 = -((Λ⁻¹).val *ᵥ g.1) := by
    change -lorentzAction (sl2c_to_lorentz g.2⁻¹) g.1 = -((Λ⁻¹).val *ᵥ g.1)
    rw [map_inv]; rfl
  have hginv2 : sl2c_to_lorentz (g⁻¹).2 = Λ⁻¹ := by
    change sl2c_to_lorentz g.2⁻¹ = Λ⁻¹; exact map_inv sl2c_to_lorentz g.2
  have harg : WithLp.toLp 2
      ((sl2c_to_lorentz (g⁻¹).2).valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p')) =
      massShellEmbed m hm p := by
    rw [hginv2, massShellEmbed_shellMap' m hm Λ p, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, lorentz_inv_transpose_mul_transpose' Λ, Matrix.one_mulVec,
      WithLp.toLp_ofLp]
  have hphase : 2 * Real.pi * inner ℝ (WithLp.toLp 2 (g⁻¹).1) (massShellEmbed m hm p') =
      -(∑ μ : Fin 4, g.1 μ * LinearizedEinsteinExistence.waveMomentum4 m hm p μ) := by
    rw [hginv1, massShellEmbed_shellMap' m hm Λ p]
    have hinner : inner ℝ (WithLp.toLp 2 (-((Λ⁻¹).val *ᵥ g.1)))
        (WithLp.toLp 2 (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p))) =
        -dotProduct ((Λ⁻¹).val *ᵥ g.1) (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ * (-((Λ⁻¹).val *ᵥ g.1) μ) =
        -(((Λ⁻¹).val *ᵥ g.1) μ * (Λ.valᵀ *ᵥ WithLp.ofLp (massShellEmbed m hm p)) μ)
      ring
    have hdot_t : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ),
        dotProduct u (Aᵀ *ᵥ v) = dotProduct (A *ᵥ u) v := fun A u v => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hdot_t, Matrix.mulVec_mulVec, lorentz_mul_inv' Λ, Matrix.one_mulVec]
    have hdot_eq : dotProduct g.1 (WithLp.ofLp (massShellEmbed m hm p)) =
        ∑ μ : Fin 4, g.1 μ * massShellEmbed m hm p μ := rfl
    rw [hdot_eq, mul_neg, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun μ _ => ?_)
    unfold LinearizedEinsteinExistence.waveMomentum4; ring
  unfold massShellRestrictionFn
  rw [hF (poincareActTestFn g⁻¹ f) (massShellEmbed m hm p'),
    hF f (massShellEmbed m hm p),
    PoincareFourierAction.fourierInv_poincareActTestFn g⁻¹ f (massShellEmbed m hm p')]
  exact congrArg₂ (· * ·)
    (congrArg Complex.exp (congrArg (· * Complex.I) (congrArg Complex.ofReal hphase)))
    (congrArg (FourierTransform.fourierInv (fun y => (f y : ℂ))) harg)

private theorem monopoleWeight_poincareInv_shellMap (m : ℝ) (hm : 0 < m) (G : ℝ)
    (g : PoincareCover) (f : SchwartzSpace4) (p : PauliJordan.Momentum) :
    monopoleWeight m hm G (poincareActTestFn g⁻¹ f)
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz (sl2c_to_lorentz g.2)) p) =
      monopoleWeight m hm G f p := by
  unfold monopoleWeight
  rw [massShellRestrictionFn_poincareInv_shellMap' m hm g f p, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem dipoleWeight_poincareInv_shellMap (m : ℝ) (hm : 0 < m) (G : ℝ)
    (g : PoincareCover) (f : SchwartzSpace4) (p : PauliJordan.Momentum) (k : Fin 3) :
    let Λ := sl2c_to_lorentz g.2
    let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
    let p' := MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p
    dipoleWeight m hm G (poincareActTestFn g⁻¹ f) k p' =
      monopoleWeight m hm G f p * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) +
      ∑ l : Fin 3,
        ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) *
          dipoleWeight m hm G f l p := by
  intro Λ b p'
  set f' := poincareActTestFn g⁻¹ f
  set ψ : PauliJordan.Momentum → PauliJordan.Momentum :=
    MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ⁻¹)
  have hψp' : ψ p' = p := by
    dsimp only [ψ, p']
    rw [← MassShellLorentz.shellMap_mul m hm, transposeLorentz_inv_mul Λ,
      MassShellLorentz.shellMap_one]
  have hginv_eq : ∀ q : PauliJordan.Momentum,
      massShellRestrictionFn m hm f (ψ q) =
        Complex.exp (((∑ μ : Fin 4, b μ * LinearizedEinsteinExistence.waveMomentum4 m hm q μ : ℝ)
          : ℂ) * Complex.I) * massShellRestrictionFn m hm f' q := fun q => by
    have h1 := massShellRestrictionFn_poincareInv_shellMap' m hm g⁻¹ f' q
    have hact : poincareActTestFn (g⁻¹)⁻¹ f' = f := by
      rw [inv_inv]; exact poincareActTestFn_act_inv g f
    have hΛinv : sl2c_to_lorentz (g⁻¹).2 = Λ⁻¹ := by
      change sl2c_to_lorentz g.2⁻¹ = Λ⁻¹; exact map_inv sl2c_to_lorentz g.2
    have hg1 : (g⁻¹).1 = -b := by
      change -lorentzAction (sl2c_to_lorentz g.2⁻¹) g.1 = -((Λ⁻¹).val *ᵥ g.1)
      rw [map_inv]; rfl
    rw [hact, hΛinv, hg1] at h1
    have hph : -(∑ μ : Fin 4, (-b) μ * LinearizedEinsteinExistence.waveMomentum4 m hm q μ) =
        ∑ μ : Fin 4, b μ * LinearizedEinsteinExistence.waveMomentum4 m hm q μ := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [hph] at h1
    exact h1
  let θ : PauliJordan.Momentum → ℝ := fun q =>
    ∑ μ : Fin 4, b μ * LinearizedEinsteinExistence.waveMomentum4 m hm q μ
  have hθ_eq : θ = fun q =>
      2 * Real.pi * (b 0 * onShellEnergy m hm q +
        (b 1 * q 0 + b 2 * q 1 + b 3 * q 2)) := by
    funext q; dsimp only [θ]
    rw [Fin.sum_univ_four]
    have h0 : LinearizedEinsteinExistence.waveMomentum4 m hm q 0 =
        2 * Real.pi * onShellEnergy m hm q := rfl
    have h1 : LinearizedEinsteinExistence.waveMomentum4 m hm q 1 = 2 * Real.pi * q 0 := rfl
    have h2 : LinearizedEinsteinExistence.waveMomentum4 m hm q 2 = 2 * Real.pi * q 1 := rfl
    have h3 : LinearizedEinsteinExistence.waveMomentum4 m hm q 3 = 2 * Real.pi * q 2 := rfl
    rw [h0, h1, h2, h3]; ring
  have hω_fd : HasFDerivAt (onShellEnergy m hm)
      ((onShellEnergy m hm p')⁻¹ • innerSL ℝ p') p' := by
    have h := ((hasStrictFDerivAt_norm_sq p').hasFDerivAt.add_const (m ^ 2)).sqrt
      (by positivity : ‖p'‖ ^ 2 + m ^ 2 ≠ 0)
    have hfun : onShellEnergy m hm = fun q : PauliJordan.Momentum => Real.sqrt (‖q‖ ^ 2 + m ^ 2) :=
      funext fun _ => rfl
    rw [hfun]
    convert h using 1
    ext v
    simp only [onShellEnergy, smul_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [(onShellEnergy_pos m hm p').ne']
  let e0 : PauliJordan.Momentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : PauliJordan.Momentum := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : PauliJordan.Momentum := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let Lθ : PauliJordan.Momentum →L[ℝ] ℝ :=
    (2 * Real.pi) • (b 0 • ((onShellEnergy m hm p')⁻¹ • innerSL ℝ p') +
      (b 1 • innerSL ℝ e0 + b 2 • innerSL ℝ e1 + b 3 • innerSL ℝ e2))
  have hθ_fd : HasFDerivAt θ Lθ p' := by
    have hθ_eq' : θ = fun q =>
        2 * Real.pi * (b 0 * onShellEnergy m hm q +
          (b 1 * inner ℝ e0 q + b 2 * inner ℝ e1 q + b 3 * inner ℝ e2 q)) := by
      rw [hθ_eq]
      funext q
      simp [e0, e1, e2]
    rw [hθ_eq']
    have hlin : HasFDerivAt (fun q : PauliJordan.Momentum =>
        b 1 * inner ℝ e0 q + b 2 * inner ℝ e1 q + b 3 * inner ℝ e2 q)
        (b 1 • innerSL ℝ e0 + b 2 • innerSL ℝ e1 + b 3 • innerSL ℝ e2) p' :=
      (((innerSL ℝ e0).hasFDerivAt.const_mul (b 1)).add
        ((innerSL ℝ e1).hasFDerivAt.const_mul (b 2))).add
        ((innerSL ℝ e2).hasFDerivAt.const_mul (b 3))
    exact ((hω_fd.const_mul (b 0)).add hlin).const_mul (2 * Real.pi)
  set F := massShellRestrictionFn m hm f
  set F' := massShellRestrictionFn m hm f'
  have hF_diff : DifferentiableAt ℝ F p := by
    have heq : F = ⇑(massShellRestrictionSchwartz m hm f) :=
      funext fun q => (massShellRestrictionSchwartz_eq m hm f q).symm
    rw [heq]; exact (massShellRestrictionSchwartz m hm f).smooth'.differentiable (by simp) p
  have hF'_diff : DifferentiableAt ℝ F' p' := by
    have heq : F' = ⇑(massShellRestrictionSchwartz m hm f') :=
      funext fun q => (massShellRestrictionSchwartz_eq m hm f' q).symm
    rw [heq]; exact (massShellRestrictionSchwartz m hm f').smooth'.differentiable (by simp) p'
  have hψ_fd : HasFDerivAt ψ
      (MassShellLorentz.jacobian m (MassShellLorentz.transposeLorentz Λ⁻¹) p') p' :=
    MassShellLorentz.shellMap_hasFDerivAt m hm (MassShellLorentz.transposeLorentz Λ⁻¹) p'
  have hlhs_fd : HasFDerivAt (fun q => F (ψ q))
      ((fderiv ℝ F p).comp
        (MassShellLorentz.jacobian m (MassShellLorentz.transposeLorentz Λ⁻¹) p')) p' := by
    have hcomp := (hψp' ▸ hF_diff.hasFDerivAt).comp p' hψ_fd
    rw [hψp'] at hcomp
    exact hcomp
  have hexp_fd : HasFDerivAt (fun q => Complex.exp ((θ q : ℂ) * Complex.I))
      ((Complex.exp ((θ p' : ℂ) * Complex.I) * Complex.I) •
        (Complex.ofRealCLM.comp Lθ)) p' := by
    have h1 : HasFDerivAt (fun q => (θ q : ℂ) * Complex.I)
        (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
          (Complex.ofRealCLM.comp Lθ)) p' := by
      have hmul : HasFDerivAt (fun z : ℂ => z * Complex.I)
          ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) ((θ p' : ℂ)) := by
        have hfun : (fun z : ℂ => z * Complex.I) =
            ⇑((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ) :=
          funext fun z => by simp [mul_comm]
        rw [hfun]
        exact ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
      exact hmul.comp p' (Complex.ofRealCLM.hasFDerivAt.comp p' hθ_fd)
    have h2 := ((Complex.hasDerivAt_exp ((θ p' : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp
      p' h1
    have hclm : ((Complex.exp ((θ p' : ℂ) * Complex.I) * Complex.I) •
          (Complex.ofRealCLM.comp Lθ)) =
        (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ p' : ℂ) * Complex.I)))).comp
          (((Complex.I : ℂ) • ContinuousLinearMap.id ℝ ℂ).comp
            (Complex.ofRealCLM.comp Lθ)) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [hclm]
    exact h2
  have hrhs_fd := hexp_fd.mul hF'_diff.hasFDerivAt
  have heq_fn : (fun q => F (ψ q)) = fun q => Complex.exp ((θ q : ℂ) * Complex.I) * F' q :=
    funext hginv_eq
  rw [heq_fn] at hlhs_fd
  have hderiv_eq := congrArg (fun L => L (EuclideanSpace.single k (1 : ℝ)))
    (hlhs_fd.unique hrhs_fd)
  have hJ_vec : MassShellLorentz.jacobian m (MassShellLorentz.transposeLorentz Λ⁻¹) p'
      (EuclideanSpace.single k (1 : ℝ)) =
      ∑ l : Fin 3,
        ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) •
          EuclideanSpace.single l (1 : ℝ) := by
    ext l
    change (∑ j : Fin 3, ((Λ⁻¹).val j.succ l.succ +
        (Λ⁻¹).val 0 l.succ * (p' j / onShellEnergy m hm p')) *
        (EuclideanSpace.single k (1 : ℝ) : PauliJordan.Momentum) j) =
      (∑ i : Fin 3, ((Λ⁻¹).val k.succ i.succ +
        (Λ⁻¹).val 0 i.succ * (p' k / onShellEnergy m hm p')) •
        (EuclideanSpace.single i (1 : ℝ) : PauliJordan.Momentum)) l
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases l <;> fin_cases k <;> simp [Fin.sum_univ_three]
  have hlhs_val : (fderiv ℝ F p)
      (MassShellLorentz.jacobian m (MassShellLorentz.transposeLorentz Λ⁻¹) p'
        (EuclideanSpace.single k (1 : ℝ))) =
      ∑ l : Fin 3,
        ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) •
          fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ)) := by
    rw [hJ_vec, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
  have hθ_val : Lθ (EuclideanSpace.single k (1 : ℝ)) =
      2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) := by
    change 2 * Real.pi * (b 0 * ((onShellEnergy m hm p')⁻¹ * inner ℝ p'
        (EuclideanSpace.single k (1 : ℝ))) +
      (b 1 * inner ℝ e0 (EuclideanSpace.single k (1 : ℝ)) +
       b 2 * inner ℝ e1 (EuclideanSpace.single k (1 : ℝ)) +
       b 3 * inner ℝ e2 (EuclideanSpace.single k (1 : ℝ)))) = _
    simp only [e0, e1, e2, EuclideanSpace.inner_single_right]
    fin_cases k <;> simp <;> ring
  have hrhs_val : ((Complex.exp ((θ p' : ℂ) * Complex.I) • fderiv ℝ F' p' +
      F' p' • ((Complex.exp ((θ p' : ℂ) * Complex.I) * Complex.I) •
        (Complex.ofRealCLM.comp Lθ)))
      (EuclideanSpace.single k (1 : ℝ))) =
      Complex.exp ((θ p' : ℂ) * Complex.I) *
        (fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
          (((2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) : ℝ) : ℂ) *
            Complex.I) * F' p') := by
    change Complex.exp ((θ p' : ℂ) * Complex.I) * fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
      F' p' * ((Complex.exp ((θ p' : ℂ) * Complex.I) * Complex.I) *
        (Lθ (EuclideanSpace.single k (1 : ℝ)) : ℂ)) = _
    rw [hθ_val]; push_cast; ring
  simp only [ContinuousLinearMap.comp_apply] at hderiv_eq
  rw [hlhs_val, hrhs_val] at hderiv_eq
  have hFp_eq : F p = Complex.exp ((θ p' : ℂ) * Complex.I) * F' p' := by
    simpa only [hψp'] using hginv_eq p'
  have hprod := congrArg (fun z : ℂ => (starRingEnd ℂ) (F p) * z) hderiv_eq
  have hexp_conj : (starRingEnd ℂ) (Complex.exp ((θ p' : ℂ) * Complex.I)) *
      Complex.exp ((θ p' : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h0 : (θ p' : ℂ) * -Complex.I + (θ p' : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hrhs_simp : (starRingEnd ℂ) (F p) * (Complex.exp ((θ p' : ℂ) * Complex.I) *
      (fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
        (((2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) : ℝ) : ℂ) *
          Complex.I) * F' p')) =
      (starRingEnd ℂ) (F' p') * fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
        (((2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) * ‖F' p'‖ ^ 2 : ℝ)
          : ℂ) * Complex.I) := by
    rw [hFp_eq, map_mul]
    have hnorm : (starRingEnd ℂ) (F' p') * F' p' = ((‖F' p'‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (starRingEnd ℂ) (Complex.exp ((θ p' : ℂ) * Complex.I)) * (starRingEnd ℂ) (F' p') *
          (Complex.exp ((θ p' : ℂ) * Complex.I) *
            (fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
              (((2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) : ℝ) : ℂ) *
                Complex.I) * F' p'))
        = ((starRingEnd ℂ) (Complex.exp ((θ p' : ℂ) * Complex.I)) *
            Complex.exp ((θ p' : ℂ) * Complex.I)) *
          ((starRingEnd ℂ) (F' p') * fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ)) +
            (((2 * Real.pi * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) : ℝ) : ℂ) *
              Complex.I) * ((starRingEnd ℂ) (F' p') * F' p')) := by ring
      _ = _ := by rw [hexp_conj, one_mul, hnorm]; push_cast; ring
  rw [hrhs_simp] at hprod
  have him := congrArg Complex.im hprod
  simp only [Finset.mul_sum, Complex.im_sum, Complex.add_im, Complex.mul_I_im,
    Complex.ofReal_re] at him
  have hlhs_im : ∀ l : Fin 3,
      ((starRingEnd ℂ) (F p) *
        (((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) •
          fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ)))).im =
      ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) *
        ((starRingEnd ℂ) (F p) * fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ))).im := fun l => by
    rw [Complex.real_smul, ← mul_assoc, mul_comm ((starRingEnd ℂ) (F p)), mul_assoc,
      Complex.im_ofReal_mul]
  simp_rw [hlhs_im] at him
  have hnorm_eq : ‖F' p'‖ = ‖F p‖ := by
    rw [hFp_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq] at him
  have hscaled := congrArg (fun r : ℝ => -(G * m) * r) him
  change -(G * m) * ∑ l : Fin 3, _ = _ at hscaled
  rw [Finset.mul_sum] at hscaled
  unfold dipoleWeight monopoleWeight
  change -(G * m) * ((starRingEnd ℂ) (F' p') *
      fderiv ℝ F' p' (EuclideanSpace.single k (1 : ℝ))).im =
    2 * Real.pi * G * m * ‖F p‖ ^ 2 * (b k.succ + b 0 * (p' k / onShellEnergy m hm p')) +
    ∑ l : Fin 3,
      ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) *
        (-(G * m) * ((starRingEnd ℂ) (F p) * fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ))).im)
  have hsum_eq : ∑ l : Fin 3,
      -(G * m) * (((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) *
        ((starRingEnd ℂ) (F p) * fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ))).im) =
      ∑ l : Fin 3,
        ((Λ⁻¹).val k.succ l.succ + (Λ⁻¹).val 0 l.succ * (p' k / onShellEnergy m hm p')) *
          (-(G * m) *
            ((starRingEnd ℂ) (F p) * fderiv ℝ F p (EuclideanSpace.single l (1 : ℝ))).im) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum_eq] at hscaled
  linarith

private theorem stdEdgeParam_add_shift_lorentzInner_lower (B : ℝ) (hB : 0 ≤ B) :
    ∃ R₀ : ℝ, 5 ≤ R₀ ∧ ∀ (w : Fin 4 → ℝ), ‖w‖ ≤ B → ∀ y : Fin 2 → ℝ,
      ‖LinearizedAreaIdentity.stdEdgeParam 0 y + w‖ ≤ (B + 1) * (1 + ‖y‖) ∧
      (R₀ ≤ ‖y‖ →
        (1 / 2) * ‖y‖ ^ 2 ≤ lorentzInner
            (LinearizedAreaIdentity.stdEdgeParam 0 y + w)
            (LinearizedAreaIdentity.stdEdgeParam 0 y + w) ∧
        8 < lorentzInner
            (LinearizedAreaIdentity.stdEdgeParam 0 y + w)
            (LinearizedAreaIdentity.stdEdgeParam 0 y + w)) := by
  let R₀ : ℝ := max 5 (16 * B + 4)
  refine ⟨R₀, le_max_left _ _, fun w hw y => ⟨?_, fun hy => ?_⟩⟩
  · have hstd : ‖LinearizedAreaIdentity.stdEdgeParam 0 y‖ ≤ ‖y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      fin_cases i
      · simp [LinearizedAreaIdentity.stdEdgeParam, norm_nonneg]
      · simp [LinearizedAreaIdentity.stdEdgeParam, norm_nonneg]
      · simpa [LinearizedAreaIdentity.stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm y 0
      · simpa [LinearizedAreaIdentity.stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm y 1
    calc ‖LinearizedAreaIdentity.stdEdgeParam 0 y + w‖
        ≤ ‖LinearizedAreaIdentity.stdEdgeParam 0 y‖ + ‖w‖ := norm_add_le _ _
      _ ≤ ‖y‖ + B := add_le_add hstd hw
      _ ≤ (B + 1) * (1 + ‖y‖) := by nlinarith [norm_nonneg y]
  · have hw_i : ∀ i : Fin 4, |w i| ≤ B := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i) hw
    have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
    have hyn_sq : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
      have hmax : ‖y‖ ≤ max |y 0| |y 1| :=
        (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i => by
          fin_cases i
          · simpa [Real.norm_eq_abs] using le_max_left |y 0| |y 1|
          · simpa [Real.norm_eq_abs] using le_max_right |y 0| |y 1|
      have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hmax 2
      rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 1)]
      · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 0)]
    have hy5 : 5 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
    have hyB : 16 * B + 4 ≤ ‖y‖ := le_trans (le_max_right _ _) hy
    have hw0_sq : w 0 ^ 2 ≤ (1 / 4) * ‖y‖ ^ 2 := by
      have h1 : 2 * |w 0| ≤ ‖y‖ := by linarith [hw_i 0]
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * |w 0|) h1 2
      rw [mul_pow, sq_abs] at h2; linarith
    have hcross2 : -(2 * B * ‖y‖) ≤ 2 * y 0 * w 2 := by
      have h1 : |2 * y 0 * w 2| ≤ 2 * B * ‖y‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hy0 (hw_i 2) (abs_nonneg _) (norm_nonneg y)
        linarith
      linarith [(abs_le.mp h1).1]
    have hcross3 : -(2 * B * ‖y‖) ≤ 2 * y 1 * w 3 := by
      have h1 : |2 * y 1 * w 3| ≤ 2 * B * ‖y‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hy1 (hw_i 3) (abs_nonneg _) (norm_nonneg y)
        linarith
      linarith [(abs_le.mp h1).1]
    have h4B : 4 * B * ‖y‖ ≤ (1 / 4) * ‖y‖ ^ 2 := by
      have h1 : 16 * B ≤ ‖y‖ := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
      linarith
    have hli : lorentzInner (LinearizedAreaIdentity.stdEdgeParam 0 y + w)
        (LinearizedAreaIdentity.stdEdgeParam 0 y + w) =
        -(w 0 ^ 2) + w 1 ^ 2 + (y 0 ^ 2 + y 1 ^ 2) +
          (2 * y 0 * w 2 + 2 * y 1 * w 3) + (w 2 ^ 2 + w 3 ^ 2) := by
      simp only [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
        Fin.sum_univ_four, Pi.add_apply, LinearizedAreaIdentity.stdEdgeParam,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    have hlow : (1 / 2) * ‖y‖ ^ 2 ≤ lorentzInner (LinearizedAreaIdentity.stdEdgeParam 0 y + w)
        (LinearizedAreaIdentity.stdEdgeParam 0 y + w) := by
      rw [hli]
      linarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3),
        hw0_sq, hyn_sq, hcross2, hcross3, h4B]
    have h25 : (25 : ℝ) ≤ ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hy5 2; linarith
    exact ⟨hlow, by linarith⟩

private theorem temperate_hom_shifted_plane_pointwise
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (w : Fin 4 → ℝ), ‖w‖ ≤ B →
      ∀ (y : Fin 2 → ℝ) (u : Fin 4 → ℝ),
        |K (u, LinearizedAreaIdentity.stdEdgeParam 0 y + w)| ≤
          C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
  obtain ⟨N, C₀, hC₀, hb0⟩ := hasTemperateGrowth_slice_bound hK 0
  obtain ⟨R₀, hR₀5, hlow⟩ := stdEdgeParam_add_shift_lorentzInner_lower B hB
  let C₁ : ℝ := B + 1
  let M_bd : ℝ := max (C₁ * (1 + R₀)) (8 * C₁)
  have hM_nn : 0 ≤ M_bd := le_trans (by positivity) (le_max_left _ _)
  let K_c : ℝ := C₀ * (1 + M_bd) ^ N * max ((1 + R₀) ^ d) ((8 : ℝ) ^ d)
  refine ⟨N, K_c, by positivity, fun w hw y u => ?_⟩
  have h0_bound : ∀ z : Fin 4 → ℝ, ‖z‖ ≤ M_bd →
      |K (u, z)| ≤ C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N := fun z hz => by
    have h1 := hb0 u z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 : 1 + ‖u‖ + ‖z‖ ≤ (1 + M_bd) * (1 + ‖u‖) := by
      nlinarith [norm_nonneg u, norm_nonneg z]
    calc |K (u, z)| ≤ C₀ * (1 + ‖u‖ + ‖z‖) ^ N := h1
      _ ≤ C₀ * ((1 + M_bd) * (1 + ‖u‖)) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 N) hC₀
      _ = C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N := by rw [mul_pow]; ring
  set x := LinearizedAreaIdentity.stdEdgeParam 0 y + w
  have hx_norm : ‖x‖ ≤ C₁ * (1 + ‖y‖) := (hlow w hw y).1
  by_cases hy : ‖y‖ < R₀
  · have hx_le : ‖x‖ ≤ M_bd :=
      hx_norm.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (le_max_left _ _))
    have h1y_le : (1 + ‖y‖) ^ d ≤ (1 + R₀) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ d)]
    calc |K (u, x)| * (1 + ‖y‖) ^ d
        ≤ (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) * (1 + R₀) ^ d :=
          mul_le_mul (h0_bound x hx_le) h1y_le (by positivity) (by positivity)
      _ ≤ (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) * max ((1 + R₀) ^ d) ((8 : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      _ = K_c * (1 + ‖u‖) ^ N := by dsimp only [K_c]; ring
  · push Not at hy
    obtain ⟨hli_half, hli_gt8⟩ := (hlow w hw y).2 hy
    let t : ℝ := Real.sqrt (lorentzInner x x) / 2
    have hli_pos : 0 < lorentzInner x x := by linarith
    have ht_ge1 : 1 ≤ t := by
      have hsq : 2 < Real.sqrt (lorentzInner x x) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      dsimp only [t]; linarith
    have ht_pos : 0 < t := by linarith
    have h1y_le_8t : 1 + ‖y‖ ≤ 8 * t := by
      have h1 : (‖y‖ / 3) ^ 2 ≤ t ^ 2 := by
        dsimp only [t]; rw [div_pow, div_pow, Real.sq_sqrt hli_pos.le]; norm_num; linarith
      have h2 : ‖y‖ / 3 ≤ t := by nlinarith [norm_nonneg y, ht_pos]
      linarith
    let z : Fin 4 → ℝ := t⁻¹ • x
    have htz : t • z = x := by simp [z, smul_smul, mul_inv_cancel₀ ht_pos.ne']
    have hz_li : lorentzInner z z = 4 := by
      dsimp only [z]; rw [lorentzInner_smul_self, inv_pow]
      have ht2 : t ^ 2 = lorentzInner x x / 4 := by
        dsimp only [t]; rw [div_pow, Real.sq_sqrt hli_pos.le]; norm_num
      rw [ht2]; field_simp [hli_pos.ne']
    have hz_norm : ‖z‖ ≤ M_bd := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      have hdiv : C₁ * (1 + ‖y‖) / t ≤ 8 * C₁ := by
        rw [div_le_iff₀ ht_pos]; nlinarith [show 0 < C₁ by positivity]
      calc t⁻¹ * ‖x‖ ≤ t⁻¹ * (C₁ * (1 + ‖y‖)) :=
            mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr ht_pos.le)
        _ = C₁ * (1 + ‖y‖) / t := by ring
        _ ≤ 8 * C₁ := hdiv
        _ ≤ M_bd := le_max_right _ _
    have hKeq : K (u, x) = t⁻¹ ^ d * K (u, z) := by
      rw [← htz]; exact hhom u z t (by linarith) ht_ge1
    have hinv_le : t⁻¹ ≤ 8 / (1 + ‖y‖) := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht_pos (by positivity : 0 < 1 + ‖y‖)]; linarith
    rw [hKeq, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr ht_pos) d)]
    calc t⁻¹ ^ d * |K (u, z)|
        ≤ (8 / (1 + ‖y‖)) ^ d * (C₀ * (1 + M_bd) ^ N * (1 + ‖u‖) ^ N) :=
          mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr ht_pos.le) hinv_le d)
            (h0_bound z hz_norm) (abs_nonneg _) (by positivity)
      _ = (C₀ * (1 + M_bd) ^ N * (8 : ℝ) ^ d) * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
          rw [div_pow]; ring
      _ ≤ K_c * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ d := by
          dsimp only [K_c]; gcongr; exact le_max_right _ _

private theorem hasDerivAt_shift_line {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (z v : Fin 4 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • v)) (∑ μ : Fin 4, v μ * pd μ f (z + t • v)) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add z
  have hd := (hf.differentiable (by simp) (z + t • v)).hasFDerivAt.comp_hasDerivAt t hline
  have hv : v = ∑ μ : Fin 4, v μ • Pi.single μ (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have heq : fderiv ℝ f (z + t • v) v = ∑ μ : Fin 4, v μ * pd μ f (z + t • v) := by
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
  rwa [heq] at hd

private theorem temperate_hom_mvt_1
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v : Fin 4 → ℝ), ‖v‖ ≤ B →
      ∀ (y : Fin 2 → ℝ) (u : Fin 4 → ℝ),
        |K (u, LinearizedAreaIdentity.stdEdgeParam 0 y + v) -
            K (u, LinearizedAreaIdentity.stdEdgeParam 0 y)| ≤
          C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 1) := by
  have hpd := fun μ : Fin 4 => temperate_hom_shifted_plane_pointwise
    (hasTemperateGrowth_pd_pair hK μ) (hom_inv_pow_pd hK hhom μ) B hB
  choose Nμ Cμ hCμ0 hCμ using hpd
  let N : ℕ := ∑ μ : Fin 4, Nμ μ
  let C : ℝ := B * ∑ μ : Fin 4, Cμ μ
  refine ⟨N, C, mul_nonneg hB (Finset.sum_nonneg fun _ _ => hCμ0 _), fun v hv y u => ?_⟩
  set z := LinearizedAreaIdentity.stdEdgeParam 0 y
  have hf : ContDiff ℝ ∞ (fun w => K (u, w)) := contDiff_slice_of_temperate hK u
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => K (u, z + s • v))
      (∑ μ : Fin 4, v μ * pd μ (fun w => K (u, w)) (z + t • v)) t :=
    fun t => hasDerivAt_shift_line hf z v t
  have hcont_d : Continuous (fun t : ℝ => ∑ μ : Fin 4, v μ * pd μ (fun w => K (u, w)) (z + t • v)) := by
    have hμ : ∀ μ : Fin 4, Continuous (fun t : ℝ => v μ * pd μ (fun w => K (u, w)) (z + t • v)) :=
      fun μ => continuous_const.mul
        ((contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn μ)).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    simp_rw [Fin.sum_univ_four]
    exact (((hμ 0).fun_add (hμ 1)).fun_add (hμ 2)).fun_add (hμ 3)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hderiv t) (hcont_d.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, add_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖∑ μ : Fin 4, v μ * pd μ (fun w => K (u, w)) (z + t • v)‖ ≤
        C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 1) := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htv : ‖t • v‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
    rw [Real.norm_eq_abs]
    calc |∑ μ : Fin 4, v μ * pd μ (fun w => K (u, w)) (z + t • v)|
        ≤ ∑ μ : Fin 4, |v μ * pd μ (fun w => K (u, w)) (z + t • v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin 4, B * (Cμ μ * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 1)) := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [abs_mul]
          have hvμ : |v μ| ≤ B :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v μ) hv
          have hNle : Nμ μ ≤ N := Finset.single_le_sum (f := Nμ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
          have hpow : (1 + ‖u‖) ^ Nμ μ ≤ (1 + ‖u‖) ^ N :=
            pow_le_pow_right₀ (by linarith [norm_nonneg u]) hNle
          have h1 := (hCμ μ (t • v) htv y u).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hCμ0 μ)) (by positivity))
          exact mul_le_mul hvμ h1 (abs_nonneg _) hB
      _ = C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 1) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
          dsimp only [C]; ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hI
  exact hI

private theorem temperate_hom_mvt_2
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} {d : ℕ}
    (hK : Function.HasTemperateGrowth K)
    (hhom : ∀ (u z : Fin 4 → ℝ) (t : ℝ), 2 < lorentzInner z z → 1 ≤ t →
      K (u, t • z) = t⁻¹ ^ d * K (u, z))
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (v : Fin 4 → ℝ), ‖v‖ ≤ B →
      ∀ (y : Fin 2 → ℝ) (u : Fin 4 → ℝ),
        |K (u, LinearizedAreaIdentity.stdEdgeParam 0 y + v) -
            K (u, LinearizedAreaIdentity.stdEdgeParam 0 y) -
            ∑ μ : Fin 4, v μ * pd μ (fun w => K (u, w))
              (LinearizedAreaIdentity.stdEdgeParam 0 y)| ≤
          C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2) := by
  have hpd2 := fun μ ν : Fin 4 => temperate_hom_shifted_plane_pointwise
    (hasTemperateGrowth_pd_pair (hasTemperateGrowth_pd_pair hK ν) μ)
    (hom_inv_pow_pd (hasTemperateGrowth_pd_pair hK ν) (hom_inv_pow_pd hK hhom ν) μ) B hB
  choose N2 C2 hC20 hC2 using hpd2
  let N : ℕ := ∑ μ : Fin 4, ∑ ν : Fin 4, N2 μ ν
  let C : ℝ := B ^ 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, C2 μ ν
  refine ⟨N, C, mul_nonneg (sq_nonneg B)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC20 _ _), fun v hv y u => ?_⟩
  set z := LinearizedAreaIdentity.stdEdgeParam 0 y
  have hf : ContDiff ℝ ∞ (fun w => K (u, w)) := contDiff_slice_of_temperate hK u
  let φ : ℝ → ℝ := fun t => K (u, z + t • v)
  let φ' : ℝ → ℝ := fun t => ∑ ν : Fin 4, v ν * pd ν (fun w => K (u, w)) (z + t • v)
  let φ'' : ℝ → ℝ := fun t => ∑ ν : Fin 4, ∑ μ : Fin 4,
    v ν * (v μ * pd μ (pd ν (fun w => K (u, w))) (z + t • v))
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t => hasDerivAt_shift_line hf z v t
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := fun t => by
    refine HasDerivAt.fun_sum fun ν _ => ?_
    have hsm_ν : ContDiff ℝ ∞ (pd ν (fun w => K (u, w))) :=
      contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn ν)
    have h1 := (hasDerivAt_shift_line hsm_ν z v t).const_mul (v ν)
    rwa [Finset.mul_sum] at h1
  have hψ : ∀ t, HasDerivAt (fun s => φ s + (1 - s) * φ' s) ((1 - t) * φ'' t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      simpa using h
    have h := (hφ t).fun_add (hlin.fun_mul (hφ' t))
    convert h using 1; ring
  have hcont_dd : Continuous (fun t : ℝ => (1 - t) * φ'' t) := by
    have hμν : ∀ ν μ : Fin 4, Continuous (fun t : ℝ =>
        v ν * (v μ * pd μ (pd ν (fun w => K (u, w))) (z + t • v))) := fun ν μ =>
      continuous_const.mul (continuous_const.mul
        ((contDiffOn_univ.mp (smooth_pd isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn ν) μ)).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))))
    let gν : Fin 4 → ℝ → ℝ := fun ν t =>
      ∑ μ : Fin 4, v ν * (v μ * pd μ (pd ν (fun w => K (u, w))) (z + t • v))
    have hν : ∀ ν : Fin 4, Continuous (gν ν) := fun ν => by
      dsimp only [gν]; simp_rw [Fin.sum_univ_four]
      exact (((hμν ν 0).fun_add (hμν ν 1)).fun_add (hμν ν 2)).fun_add (hμν ν 3)
    have hφ''c : Continuous φ'' := by
      change Continuous (fun t => ∑ ν : Fin 4, gν ν t)
      simp_rw [Fin.sum_univ_four]
      exact (((hν 0).fun_add (hν 1)).fun_add (hν 2)).fun_add (hν 3)
    exact (continuous_const.sub continuous_id).mul hφ''c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hψ t) (hcont_dd.intervalIntegrable 0 1)
  have hsub : (φ 1 + (1 - 1) * φ' 1) - (φ 0 + (1 - 0) * φ' 0) =
      K (u, z + v) - K (u, z) - ∑ ν : Fin 4, v ν * pd ν (fun w => K (u, w)) z := by
    simp only [φ, φ', one_smul, zero_smul, add_zero]; ring
  rw [hsub] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) * φ'' t‖ ≤ C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2) := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htv : ‖t • v‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
    have h1t : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - t| * |φ'' t| ≤ 1 * |φ'' t| := mul_le_mul_of_nonneg_right h1t (abs_nonneg _)
      _ = |φ'' t| := one_mul _
      _ ≤ ∑ ν : Fin 4, ∑ μ : Fin 4,
            |v ν * (v μ * pd μ (pd ν (fun w => K (u, w))) (z + t • v))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ν _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ ν : Fin 4, ∑ μ : Fin 4,
            B ^ 2 * (C2 μ ν * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2)) := by
          refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun μ _ => ?_
          rw [abs_mul, abs_mul]
          have hvν : |v ν| ≤ B :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v ν) hv
          have hvμ : |v μ| ≤ B :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v μ) hv
          have hNle : N2 μ ν ≤ N := by
            have h1 : N2 μ ν ≤ ∑ ν' : Fin 4, N2 μ ν' :=
              Finset.single_le_sum (f := fun ν' => N2 μ ν')
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν)
            have h2 : (∑ ν' : Fin 4, N2 μ ν') ≤ N :=
              Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin 4, N2 μ' ν')
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
            omega
          have hpow : (1 + ‖u‖) ^ N2 μ ν ≤ (1 + ‖u‖) ^ N :=
            pow_le_pow_right₀ (by linarith [norm_nonneg u]) hNle
          have h1 := (hC2 μ ν (t • v) htv y u).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (hC20 μ ν)) (by positivity))
          calc |v ν| * (|v μ| * |pd μ (pd ν (fun w => K (u, w))) (z + t • v)|)
              ≤ B * (B * (C2 μ ν * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2))) :=
                mul_le_mul hvν (mul_le_mul hvμ h1 (abs_nonneg _) hB) (by positivity) hB
            _ = B ^ 2 * (C2 μ ν * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2)) := by ring
      _ = C * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2) := by
          rw [Finset.sum_comm]
          have h1 : ∀ μ : Fin 4, ∑ ν : Fin 4,
              B ^ 2 * (C2 μ ν * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2)) =
              B ^ 2 * ((∑ ν : Fin 4, C2 μ ν) * (1 + ‖u‖) ^ N / (1 + ‖y‖) ^ (d + 2)) := fun μ => by
            rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
          simp_rw [h1]
          rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
          dsimp only [C]; ring
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hI
  exact hI

private theorem pullbackPerturbation_monopoleApprox_eq (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) (w : Fin 4 → ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation g (monopoleApprox m hm G f) w =
      monopoleApprox m hm G (poincareActTestFn g⁻¹ f)
        (w + ((sl2c_to_lorentz g.2)⁻¹).val *ᵥ g.1) := by
  let Λ := sl2c_to_lorentz g.2
  let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hwb : Λ.val *ᵥ (w + b) = Λ.val *ᵥ w + g.1 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lorentz_mul_inv' Λ, Matrix.one_mulVec]
  ext a b'
  have hexp : LinearizedAreaIdentity.pullbackPerturbation g (monopoleApprox m hm G f) w a b' =
      ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
        monopoleApprox m hm G f (Λ.val *ᵥ w + g.1) α β := by
    simp only [LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hexp]
  have hint : ∀ α β : Fin 4, Integrable (fun p : PauliJordan.Momentum =>
      monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) (Λ.val *ᵥ w + g.1) α β)
      (massShellMeasure m hm) := fun α β =>
    integrable_weight_mul_temperate m hm hm_cont hm_dec (smoothH0_pair_hasTemperateGrowth α β) _
  have h1 : ∀ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
      monopoleApprox m hm G f (Λ.val *ᵥ w + g.1) α β =
      ∫ p, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
        (monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) (Λ.val *ᵥ w + g.1) α β)
        ∂(massShellMeasure m hm) := fun α => by
    unfold monopoleApprox; simp only [Matrix.of_apply]
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum Finset.univ fun β _ => (hint α β).const_mul _).symm
  simp_rw [h1]
  rw [← integral_finsetSum Finset.univ fun α _ =>
    integrable_finsetSum Finset.univ fun β _ => (hint α β).const_mul _]
  have hpt : ∀ p : PauliJordan.Momentum,
      ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
        (monopoleWeight m hm G f p * smoothH0 (modeVelocity4 m hm p) (Λ.val *ᵥ w + g.1) α β) =
      monopoleWeight m hm G (poincareActTestFn g⁻¹ f)
          (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p) *
        smoothH0 (modeVelocity4 m hm
          (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p))
          (w + b) a b' := fun p => by
    rw [monopoleWeight_poincareInv_shellMap m hm G g f p, modeVelocity4_shellMap m hm Λ p,
      ← smoothH0_lorentz_covariant Λ (modeVelocity4 m hm p) (w + b) a b', hwb]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  simp_rw [hpt]
  have hmp := (MassShellLorentz.measurePreserving_shellMap m hm
    (MassShellLorentz.transposeLorentz Λ)).integral_comp
      (MassShellLorentz.shellHomeomorph m hm
        (MassShellLorentz.transposeLorentz Λ)).measurableEmbedding
      (fun p' => monopoleWeight m hm G (poincareActTestFn g⁻¹ f) p' *
        smoothH0 (modeVelocity4 m hm p') (w + b) a b')
  exact hmp

private theorem dipoleApprox_plane_deriv_uniform_decay (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) (s₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b)
          (LinearizedAreaIdentity.stdEdgeParam s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
  let Λ := sl2c_to_lorentz g.2
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  have hsingle : ∀ (j : Fin 3) (α β μ : Fin 4), ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y : Fin 2 → ℝ,
        |pd μ (fun z => ∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f j p * smoothDipoleH0 (modeVelocity4 m hm p) j.succ z α β
          ∂(massShellMeasure m hm)) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤
          C / (1 + ‖y‖) ^ 3 := fun j α β μ => by
    have hK1 := hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth α β) j.succ
    have hhom1 := hom_inv_pow_pd (smoothH0_pair_hasTemperateGrowth α β) (smoothH0_hom α β) j.succ
    obtain ⟨C, hC0, hC⟩ := temperate_hom_integral_plane_decay m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair hK1 μ) (hom_inv_pow_pd hK1 hhom1 μ) g s₀
    refine ⟨C, hC0, fun s hs y => ?_⟩
    have hpd := (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j) hK1).2 μ
      (LinearizedAreaIdentity.poincareEdgeParam g s y)
    dsimp only at hpd
    change |pd μ (fun z => ∫ p, dipoleWeight m hm G f j p *
        pd j.succ (fun w => smoothH0 (modeVelocity4 m hm p) w α β) z ∂(massShellMeasure m hm))
        (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ _
    rw [hpd]
    exact hC s hs y
  choose Cj hCj0 hCj using hsingle
  obtain ⟨KΛ, hKΛ0, hΛ_le⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ i j : Fin 4, |Λ.val i j| ≤ K :=
    ⟨∑ i : Fin 4, ∑ j : Fin 4, |Λ.val i j|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun i j => le_trans (Finset.single_le_sum (f := fun j' => |Λ.val i j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 4, |Λ.val i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  let C_raw : ℝ := ∑ j : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, Cj j α β μ
  have hCraw0 : 0 ≤ C_raw := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCj0 _ _ _ _
  refine ⟨KΛ ^ 3 * C_raw, by positivity, fun s hs y a b c => ?_⟩
  have hD_sm : ∀ α β : Fin 4, ContDiff ℝ ∞ (fun z => dipoleApprox m hm G f z α β) := fun α β => by
    change ContDiff ℝ ∞ (fun z => ∑ j : Fin 3, ∫ p, dipoleWeight m hm G f j p *
      pd j.succ (fun w => smoothH0 (modeVelocity4 m hm p) w α β) z ∂(massShellMeasure m hm))
    exact ContDiff.sum fun j _ => (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
      (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth α β) j.succ)).1
  have hD_pd : ∀ α β μ : Fin 4,
      |pd μ (fun z => dipoleApprox m hm G f z α β) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤
        (∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3 := fun α β μ => by
    have hdiff_j : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => ∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f j p * smoothDipoleH0 (modeVelocity4 m hm p) j.succ z α β
        ∂(massShellMeasure m hm)) (LinearizedAreaIdentity.poincareEdgeParam g s y) := fun j =>
      (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
        (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth α β) j.succ)).1.differentiable
          (by simp) _
    have hfun : (fun z => dipoleApprox m hm G f z α β) = fun z =>
        ∑ j : Fin 3, ∫ p : PauliJordan.Momentum, dipoleWeight m hm G f j p *
          smoothDipoleH0 (modeVelocity4 m hm p) j.succ z α β ∂(massShellMeasure m hm) := rfl
    rw [hfun, pd_sum Finset.univ (fun j _ => hdiff_j j) μ]
    calc |∑ j : Fin 3, _| ≤ ∑ j : Fin 3, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, Cj j α β μ / (1 + ‖y‖) ^ 3 :=
          Finset.sum_le_sum fun j _ => hCj j α β μ s hs y
      _ = (∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3 := (Finset.sum_div _ _ _).symm
  have hpb_eq : (fun z => LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b) =
      fun z => ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b *
        dipoleApprox m hm G f (Λ.val *ᵥ z + g.1) α β := by
    funext z
    simp only [LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have haff_pd : ∀ α β : Fin 4,
      pd c (fun z => dipoleApprox m hm G f (Λ.val *ᵥ z + g.1) α β)
          (LinearizedAreaIdentity.stdEdgeParam s y) =
        ∑ μ : Fin 4, Λ.val μ c *
          pd μ (fun w => dipoleApprox m hm G f w α β)
            (LinearizedAreaIdentity.poincareEdgeParam g s y) := fun α β => by
    have hL : HasFDerivAt (fun z : Fin 4 → ℝ => Λ.val *ᵥ z + g.1)
        (Matrix.mulVecLin Λ.val).toContinuousLinearMap (LinearizedAreaIdentity.stdEdgeParam s y) :=
      (Matrix.mulVecLin Λ.val).toContinuousLinearMap.hasFDerivAt.add_const g.1
    have hcomp := ((hD_sm α β).differentiable (by simp) _).hasFDerivAt.comp _ hL
    change fderiv ℝ ((fun w => dipoleApprox m hm G f w α β) ∘ fun z => Λ.val *ᵥ z + g.1)
      (LinearizedAreaIdentity.stdEdgeParam s y) (Pi.single c 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hv : (Matrix.mulVecLin Λ.val).toContinuousLinearMap (Pi.single c (1 : ℝ)) =
        ∑ μ : Fin 4, Λ.val μ c • Pi.single μ (1 : ℝ) := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
  have hdiff_aff : ∀ α β : Fin 4,
      DifferentiableAt ℝ (fun z => dipoleApprox m hm G f (Λ.val *ᵥ z + g.1) α β)
        (LinearizedAreaIdentity.stdEdgeParam s y) := fun α β =>
    ((hD_sm α β).differentiable (by simp) _).comp _
      (((Matrix.mulVecLin Λ.val).toContinuousLinearMap.differentiableAt).add_const g.1)
  rw [hpb_eq, pd_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
    (hdiff_aff α β).const_mul _) c]
  have hinner_pd : ∀ α : Fin 4,
      pd c (fun z => ∑ β : Fin 4, Λ.val α a * Λ.val β b *
        dipoleApprox m hm G f (Λ.val *ᵥ z + g.1) α β) (LinearizedAreaIdentity.stdEdgeParam s y) =
      ∑ β : Fin 4, Λ.val α a * Λ.val β b * ∑ μ : Fin 4, Λ.val μ c *
        pd μ (fun w => dipoleApprox m hm G f w α β)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) := fun α => by
    rw [pd_sum Finset.univ (fun β _ => (hdiff_aff α β).const_mul _) c]
    exact Finset.sum_congr rfl fun β _ => by
      rw [pd_const_mul _ (hdiff_aff α β) c, haff_pd α β]
  simp_rw [hinner_pd]
  calc |∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b * ∑ μ : Fin 4, Λ.val μ c *
          pd μ (fun w => dipoleApprox m hm G f w α β)
            (LinearizedAreaIdentity.poincareEdgeParam g s y)|
      ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
          |Λ.val α a| * |Λ.val β b| * |Λ.val μ c| *
            |pd μ (fun w => dipoleApprox m hm G f w α β)
              (LinearizedAreaIdentity.poincareEdgeParam g s y)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_))
        rw [abs_mul, abs_mul]
        calc |Λ.val α a| * |Λ.val β b| * |∑ μ : Fin 4, _|
            ≤ |Λ.val α a| * |Λ.val β b| * ∑ μ : Fin 4, |Λ.val μ c * _| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = _ := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun μ _ => by rw [abs_mul]; ring
    _ ≤ ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4,
          KΛ ^ 3 * ((∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
          Finset.sum_le_sum fun μ _ => ?_
        have h3 : |Λ.val α a| * |Λ.val β b| * |Λ.val μ c| ≤ KΛ ^ 3 := by
          calc |Λ.val α a| * |Λ.val β b| * |Λ.val μ c|
              ≤ KΛ * KΛ * KΛ := mul_le_mul (mul_le_mul (hΛ_le α a) (hΛ_le β b) (abs_nonneg _) hKΛ0)
                (hΛ_le μ c) (abs_nonneg _) (by positivity)
            _ = KΛ ^ 3 := by ring
        exact mul_le_mul h3 (hD_pd α β μ) (abs_nonneg _) (by positivity)
    _ = KΛ ^ 3 * C_raw / (1 + ‖y‖) ^ 3 := by
        have h1 : ∀ α β : Fin 4, ∑ μ : Fin 4,
            KΛ ^ 3 * ((∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3) =
            KΛ ^ 3 * ((∑ μ : Fin 4, ∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3) := fun α β => by
          rw [← Finset.mul_sum, ← Finset.sum_div]
        have h2 : ∀ α : Fin 4, ∑ β : Fin 4,
            KΛ ^ 3 * ((∑ μ : Fin 4, ∑ j : Fin 3, Cj j α β μ) / (1 + ‖y‖) ^ 3) =
            KΛ ^ 3 * ((∑ β : Fin 4, ∑ μ : Fin 4, ∑ j : Fin 3, Cj j α β μ) /
              (1 + ‖y‖) ^ 3) := fun α => by
          rw [← Finset.mul_sum, ← Finset.sum_div]
        simp_rw [h1, h2]
        rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc]
        have hswap : (∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ j : Fin 3, Cj j α β μ) = C_raw := by
          dsimp only [C_raw]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        rw [hswap]

private theorem monopoleApprox_pullback_deriv_diff_uniform (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g₀ : PoincareCover) :
    let f₀ := poincareActTestFn g₀⁻¹ f
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun w => LinearizedAreaIdentity.pullbackPerturbation g₀ (monopoleApprox m hm G f) w a b)
          (LinearizedAreaIdentity.stdEdgeParam τ y) -
        pd c (fun w => monopoleApprox m hm G f₀ w a b)
          (LinearizedAreaIdentity.stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3 := by
  intro f₀
  let Λ := sl2c_to_lorentz g₀.2
  let b₀ : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g₀.1
  let B : ℝ := ‖b₀‖ + 1
  have hB : 0 ≤ B := by positivity
  have hm_cont : Continuous (monopoleWeight m hm G f₀) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f₀).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f₀ p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f₀ M; ⟨C, hC0, fun p => (hC p).1⟩
  have hper : ∀ a b c : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ y : Fin 2 → ℝ,
      |pd c (fun w => LinearizedAreaIdentity.pullbackPerturbation g₀ (monopoleApprox m hm G f) w a b)
          (LinearizedAreaIdentity.stdEdgeParam τ y) -
        pd c (fun w => monopoleApprox m hm G f₀ w a b)
          (LinearizedAreaIdentity.stdEdgeParam 0 y)| ≤ C / (1 + ‖y‖) ^ 3 := fun a b c => by
    have hK1 := hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b) c
    have hhom1 := hom_inv_pow_pd (smoothH0_pair_hasTemperateGrowth a b) (smoothH0_hom a b) c
    obtain ⟨N, C₀, hC₀, hmvt⟩ := temperate_hom_mvt_1 hK1 hhom1 B hB
    let A : ℝ := 1 + (1 + 1 / m)
    let I_N : ℝ := ∫ p : PauliJordan.Momentum,
      |monopoleWeight m hm G f₀ p| * (1 + ‖p‖) ^ N ∂(massShellMeasure m hm)
    refine ⟨C₀ * A ^ N * I_N, mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity),
      fun τ hτ y => ?_⟩
    have hpb : (fun w => LinearizedAreaIdentity.pullbackPerturbation g₀
        (monopoleApprox m hm G f) w a b) =
        fun w => monopoleApprox m hm G f₀ (w + b₀) a b :=
      funext fun w => congrFun (congrFun (pullbackPerturbation_monopoleApprox_eq m hm G f g₀ w) a) b
    have hsm_M : ContDiff ℝ ∞ (fun w => monopoleApprox m hm G f₀ w a b) :=
      (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
        (smoothH0_pair_hasTemperateGrowth a b)).1
    have hshift_pd : pd c (fun w => monopoleApprox m hm G f₀ (w + b₀) a b)
        (LinearizedAreaIdentity.stdEdgeParam τ y) =
        pd c (fun w => monopoleApprox m hm G f₀ w a b)
          (LinearizedAreaIdentity.stdEdgeParam τ y + b₀) := by
      have hcomp := (hsm_M.differentiable (by simp) _).hasFDerivAt.comp
        (LinearizedAreaIdentity.stdEdgeParam τ y) ((hasFDerivAt_id _).add_const b₀)
      change fderiv ℝ ((fun w => monopoleApprox m hm G f₀ w a b) ∘ fun w => id w + b₀)
        (LinearizedAreaIdentity.stdEdgeParam τ y) (Pi.single c 1) = _
      rw [hcomp.fderiv]; rfl
    rw [hpb, hshift_pd]
    have hpd_int := (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
      (smoothH0_pair_hasTemperateGrowth a b)).2 c
    change |pd c (fun w => ∫ p, monopoleWeight m hm G f₀ p *
        smoothH0 (modeVelocity4 m hm p) w a b ∂(massShellMeasure m hm)) _ -
      pd c (fun w => ∫ p, monopoleWeight m hm G f₀ p *
        smoothH0 (modeVelocity4 m hm p) w a b ∂(massShellMeasure m hm)) _| ≤ _
    rw [hpd_int, hpd_int]
    let v : Fin 4 → ℝ := ![τ, τ, 0, 0] + b₀
    have hv_eq : LinearizedAreaIdentity.stdEdgeParam τ y + b₀ =
        LinearizedAreaIdentity.stdEdgeParam 0 y + v := by
      ext i; fin_cases i
      · change τ + b₀ 0 = 0 + (τ + b₀ 0); ring
      · change τ + b₀ 1 = 0 + (τ + b₀ 1); ring
      · change y 0 + b₀ 2 = y 0 + (0 + b₀ 2); ring
      · change y 1 + b₀ 3 = y 1 + (0 + b₀ 3); ring
    have hv_norm : ‖v‖ ≤ B := by
      have hτ_n : ‖(![τ, τ, 0, 0] : Fin 4 → ℝ)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
        rw [Real.norm_eq_abs]
        fin_cases i
        · exact abs_le.mpr hτ
        · exact abs_le.mpr hτ
        · simp
        · simp
      calc ‖v‖ ≤ ‖(![τ, τ, 0, 0] : Fin 4 → ℝ)‖ + ‖b₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖b₀‖ := add_le_add hτ_n le_rfl
        _ = B := by dsimp only [B]; ring
    rw [hv_eq]
    have hi1 := integrable_weight_mul_temperate m hm hm_cont hm_dec hK1
      (LinearizedAreaIdentity.stdEdgeParam 0 y + v)
    have hi2 := integrable_weight_mul_temperate m hm hm_cont hm_dec hK1
      (LinearizedAreaIdentity.stdEdgeParam 0 y)
    rw [← integral_sub hi1 hi2]
    have hdom : Integrable (fun p : PauliJordan.Momentum =>
        (C₀ * A ^ N / (1 + ‖y‖) ^ 3) * (|monopoleWeight m hm G f₀ p| * (1 + ‖p‖) ^ N))
        (massShellMeasure m hm) :=
      (integrable_poly_weight_massShell m hm hm_cont hm_dec N).const_mul _
    calc |∫ p, (monopoleWeight m hm G f₀ p *
            pd c (fun z => smoothH0 (modeVelocity4 m hm p) z a b)
              (LinearizedAreaIdentity.stdEdgeParam 0 y + v) -
          monopoleWeight m hm G f₀ p *
            pd c (fun z => smoothH0 (modeVelocity4 m hm p) z a b)
              (LinearizedAreaIdentity.stdEdgeParam 0 y)) ∂(massShellMeasure m hm)|
        ≤ ∫ p, |monopoleWeight m hm G f₀ p *
            pd c (fun z => smoothH0 (modeVelocity4 m hm p) z a b)
              (LinearizedAreaIdentity.stdEdgeParam 0 y + v) -
          monopoleWeight m hm G f₀ p *
            pd c (fun z => smoothH0 (modeVelocity4 m hm p) z a b)
              (LinearizedAreaIdentity.stdEdgeParam 0 y)| ∂(massShellMeasure m hm) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, (C₀ * A ^ N / (1 + ‖y‖) ^ 3) * (|monopoleWeight m hm G f₀ p| * (1 + ‖p‖) ^ N)
            ∂(massShellMeasure m hm) := by
          refine integral_mono (hi1.sub hi2).abs hdom fun p => ?_
          rw [← mul_sub, abs_mul]
          have hu : 1 + ‖modeVelocity4 m hm p‖ ≤ A * (1 + ‖p‖) := by
            have h1 := modeVelocity4_norm_le m hm p
            dsimp only [A]; nlinarith [norm_nonneg p, one_div_pos.mpr hm]
          have hmv := hmvt v hv_norm y (modeVelocity4 m hm p)
          calc |monopoleWeight m hm G f₀ p| * |_|
              ≤ |monopoleWeight m hm G f₀ p| *
                  (C₀ * (1 + ‖modeVelocity4 m hm p‖) ^ N / (1 + ‖y‖) ^ 3) :=
                mul_le_mul_of_nonneg_left hmv (abs_nonneg _)
            _ ≤ |monopoleWeight m hm G f₀ p| * (C₀ * (A * (1 + ‖p‖)) ^ N / (1 + ‖y‖) ^ 3) := by
                gcongr
            _ = _ := by rw [mul_pow]; ring
      _ = C₀ * A ^ N * I_N / (1 + ‖y‖) ^ 3 := by
          rw [integral_const_mul]; dsimp only [I_N]; ring
  choose Cabc hCabc0 hCabc using hper
  refine ⟨∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, Cabc a b c,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      hCabc0 _ _ _, fun τ hτ y a b c => ?_⟩
  have hle : Cabc a b c ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, Cabc a' b' c' :=
    le_trans (Finset.single_le_sum (f := fun c' => Cabc a b c')
        (fun _ _ => hCabc0 a b _) (Finset.mem_univ c))
      (le_trans (Finset.single_le_sum (f := fun b' => ∑ c' : Fin 4, Cabc a b' c')
        (fun _ _ => Finset.sum_nonneg fun _ _ => hCabc0 a _ _) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a' => ∑ b' : Fin 4, ∑ c' : Fin 4, Cabc a' b' c')
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hCabc0 _ _ _) (Finset.mem_univ a)))
  exact (hCabc a b c τ hτ y).trans (div_le_div_of_nonneg_right hle (by positivity))

private theorem integrable_weight_mul_temperate_lorentz (m : ℝ) (hm : 0 < m)
    {w : PauliJordan.Momentum → ℝ} (hw_cont : Continuous w)
    (hw_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PauliJordan.Momentum, (1 + ‖p‖) ^ M * |w p| ≤ C)
    {K : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℝ} (hK : Function.HasTemperateGrowth K)
    (Λ : RestrictedLorentzGroup) (x : Fin 4 → ℝ) :
    Integrable (fun p : PauliJordan.Momentum =>
      w p * K (modeVelocity4 m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p), x))
      (massShellMeasure m hm) := by
  obtain ⟨N0, C0, hC0, hb0⟩ := hasTemperateGrowth_slice_bound hK 0
  obtain ⟨K_inv, hKi0, hLu_all⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fin 4 → ℝ, ‖(Λ⁻¹).val *ᵥ u‖ ≤ C * ‖u‖ :=
    ⟨∑ i : Fin 4, ∑ j : Fin 4, |(Λ⁻¹).val i j|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      lorentz_inv_mulVec_norm_le Λ⟩
  let Ax : ℝ := 1 + K_inv * (1 + 1 / m) + ‖x‖
  have hAx0 : 0 ≤ Ax := by dsimp only [Ax]; positivity
  have hcont : Continuous (fun p : PauliJordan.Momentum =>
      w p * K ((Λ⁻¹).val *ᵥ modeVelocity4 m hm p, x)) :=
    hw_cont.mul ((hK.1.continuous).comp
      (((Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap.continuous.comp
        (modeVelocity4_continuous m hm)).prodMk continuous_const))
  have hfun : (fun p : PauliJordan.Momentum => w p * K (modeVelocity4 m hm
        (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p), x)) =
      fun p => w p * K ((Λ⁻¹).val *ᵥ modeVelocity4 m hm p, x) :=
    funext fun p => by rw [modeVelocity4_shellMap m hm Λ p]
  rw [hfun]
  refine ((integrable_poly_weight_massShell m hm hw_cont hw_dec N0).const_mul
    (C0 * Ax ^ N0)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hb0 ((Λ⁻¹).val *ᵥ modeVelocity4 m hm p) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hLu : ‖(Λ⁻¹).val *ᵥ modeVelocity4 m hm p‖ ≤ K_inv * ‖modeVelocity4 m hm p‖ :=
    hLu_all (modeVelocity4 m hm p)
  have hm2 : K_inv * ‖modeVelocity4 m hm p‖ ≤ K_inv * ((1 + 1 / m) * (1 + ‖p‖)) :=
    mul_le_mul_of_nonneg_left (modeVelocity4_norm_le m hm p) hKi0
  have h2 : 1 + ‖(Λ⁻¹).val *ᵥ modeVelocity4 m hm p‖ + ‖x‖ ≤ Ax * (1 + ‖p‖) := by
    have h1p : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
    have h1x : 1 + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖p‖) := le_mul_of_one_le_right (by positivity) h1p
    have hexp : Ax * (1 + ‖p‖) = (1 + ‖x‖) * (1 + ‖p‖) + K_inv * ((1 + 1 / m) * (1 + ‖p‖)) := by
      dsimp only [Ax]; ring
    linarith [hLu, hm2, h1x, hexp]
  have hpow : (1 + ‖(Λ⁻¹).val *ᵥ modeVelocity4 m hm p‖ + ‖x‖) ^ N0 ≤ (Ax * (1 + ‖p‖)) ^ N0 :=
    pow_le_pow_left₀ (by positivity) h2 N0
  calc |w p| * |K ((Λ⁻¹).val *ᵥ modeVelocity4 m hm p, x)|
      ≤ |w p| * (C0 * (Ax * (1 + ‖p‖)) ^ N0) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hpow hC0)) (abs_nonneg _)
    _ = C0 * Ax ^ N0 * (|w p| * (1 + ‖p‖) ^ N0) := by rw [mul_pow]; ring

private theorem integrable_dipole_shellMap_pd (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (Λ : RestrictedLorentzGroup) (l : Fin 3) (a b' μ : Fin 4)
    (x : Fin 4 → ℝ) :
    Integrable (fun p : PauliJordan.Momentum =>
      dipoleWeight m hm G f l p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm
          (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)) w a b') x)
      (massShellMeasure m hm) := by
  have hd_cont : Continuous (dipoleWeight m hm G f l) := by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f l p| ≤ C := fun M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 l⟩
  exact integrable_weight_mul_temperate_lorentz m hm hd_cont hd_dec
    (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b') μ) Λ x

private theorem pullback_smoothDipoleH0_eq (Λ : RestrictedLorentzGroup)
    (u x : Fin 4 → ℝ) (l : Fin 3) (a b : Fin 4) :
    (Λ.valᵀ * Matrix.of (smoothDipoleH0 u l.succ x) * Λ.val) a b =
      ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
        pd μ (fun w => smoothH0 ((Λ⁻¹).val *ᵥ u) w a b) ((Λ⁻¹).val *ᵥ x) := by
  have hcov : (fun z : Fin 4 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
      Λ.val α a * Λ.val β b * smoothH0 u z α β) =
      fun z => smoothH0 ((Λ⁻¹).val *ᵥ u) ((Λ⁻¹).val *ᵥ z) a b := by
    funext z
    have h1 := smoothH0_lorentz_covariant Λ u ((Λ⁻¹).val *ᵥ z) a b
    rw [Matrix.mulVec_mulVec, lorentz_mul_inv' Λ, Matrix.one_mulVec] at h1
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hdiff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => smoothH0 u z α β) x := fun α β =>
    (contDiff_slice_of_temperate (smoothH0_pair_hasTemperateGrowth α β) u).differentiable (by simp) x
  have hlhs : (Λ.valᵀ * Matrix.of (smoothDipoleH0 u l.succ x) * Λ.val) a b =
      pd l.succ (fun z => ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b * smoothH0 u z α β) x := by
    have hsum : (Λ.valᵀ * Matrix.of (smoothDipoleH0 u l.succ x) * Λ.val) a b =
        ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b *
          pd l.succ (fun z => smoothH0 u z α β) x := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smoothDipoleH0,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hsum, pd_sum Finset.univ (fun α _ => DifferentiableAt.fun_sum fun β _ =>
      (hdiff α β).const_mul _) l.succ]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_sum Finset.univ (fun β _ => (hdiff α β).const_mul _) l.succ]
    exact Finset.sum_congr rfl fun β _ => (pd_const_mul _ (hdiff α β) l.succ).symm
  rw [hlhs, hcov]
  have hsm' := contDiff_slice_of_temperate (smoothH0_pair_hasTemperateGrowth a b) ((Λ⁻¹).val *ᵥ u)
  have hcomp := (hsm'.differentiable (by simp) _).hasFDerivAt.comp x
    (Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ ((fun w => smoothH0 ((Λ⁻¹).val *ᵥ u) w a b) ∘
      ⇑(Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap) x (Pi.single l.succ 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv : (Matrix.mulVecLin (Λ⁻¹).val).toContinuousLinearMap (Pi.single l.succ (1 : ℝ)) =
      ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ • Pi.single μ (1 : ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl

private theorem pullbackPerturbation_dipoleApprox_eq (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) (z : Fin 4 → ℝ) (a b' : Fin 4) :
    let Λ := sl2c_to_lorentz g.2
    let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
    LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b' =
      ∑ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
        ∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f l p *
            pd μ (fun w => smoothH0 (modeVelocity4 m hm
              (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)) w a b')
              (z + b)
          ∂(massShellMeasure m hm) := by
  intro Λ b
  have hd_cont : ∀ l : Fin 3, Continuous (dipoleWeight m hm G f l) := fun l => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ l : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f l p| ≤ C := fun l M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 l⟩
  have hinv_x : (Λ⁻¹).val *ᵥ (Λ.val *ᵥ z + g.1) = z + b := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, lorentz_inv_mul' Λ, Matrix.one_mulVec]
  have hint_l : ∀ (l : Fin 3) (α β : Fin 4), Integrable (fun p : PauliJordan.Momentum =>
      dipoleWeight m hm G f l p * smoothDipoleH0 (modeVelocity4 m hm p) l.succ (Λ.val *ᵥ z + g.1) α β)
      (massShellMeasure m hm) := fun l α β =>
    integrable_weight_mul_temperate m hm (hd_cont l) (hd_dec l)
      (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth α β) l.succ) _
  have hpb : LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b' =
      ∑ l : Fin 3, ∫ p : PauliJordan.Momentum,
        dipoleWeight m hm G f l p *
          (Λ.valᵀ * Matrix.of (smoothDipoleH0 (modeVelocity4 m hm p) l.succ (Λ.val *ᵥ z + g.1)) *
            Λ.val) a b'
        ∂(massShellMeasure m hm) := by
    have hexp : LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b' =
        ∑ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
          dipoleApprox m hm G f (Λ.val *ᵥ z + g.1) α β := by
      simp only [LinearizedAreaIdentity.pullbackPerturbation, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hexp]
    unfold dipoleApprox; simp only [Matrix.of_apply, Finset.mul_sum]
    have hswap : ∀ F : Fin 4 → Fin 4 → Fin 3 → ℝ,
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ l : Fin 3, F α β l =
        ∑ l : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4, F α β l := fun F => by
      rw [Finset.sum_comm]
      trans ∑ β : Fin 4, ∑ l : Fin 3, ∑ α : Fin 4, F α β l
      · exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∀ α : Fin 4, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
        (∫ p, dipoleWeight m hm G f l p *
          smoothDipoleH0 (modeVelocity4 m hm p) l.succ (Λ.val *ᵥ z + g.1) α β
          ∂(massShellMeasure m hm)) =
        ∫ p, ∑ β : Fin 4, Λ.val α a * Λ.val β b' *
          (dipoleWeight m hm G f l p *
            smoothDipoleH0 (modeVelocity4 m hm p) l.succ (Λ.val *ᵥ z + g.1) α β)
          ∂(massShellMeasure m hm) := fun α => by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun β _ => (hint_l l α β).const_mul _).symm
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun α _ =>
      integrable_finsetSum Finset.univ fun β _ => (hint_l l α β).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hpb]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpt : ∀ p : PauliJordan.Momentum,
      dipoleWeight m hm G f l p *
        (Λ.valᵀ * Matrix.of (smoothDipoleH0 (modeVelocity4 m hm p) l.succ (Λ.val *ᵥ z + g.1)) *
          Λ.val) a b' =
      ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
        (dipoleWeight m hm G f l p *
          pd μ (fun w => smoothH0 (modeVelocity4 m hm
            (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)) w a b')
            (z + b)) := fun p => by
    rw [pullback_smoothDipoleH0_eq Λ (modeVelocity4 m hm p) (Λ.val *ᵥ z + g.1) l a b',
      hinv_x, ← modeVelocity4_shellMap m hm Λ p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  simp_rw [hpt]
  have hint_μ : ∀ μ : Fin 4, Integrable (fun p : PauliJordan.Momentum =>
      (Λ⁻¹).val μ l.succ * (dipoleWeight m hm G f l p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm
          (MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ) p)) w a b')
          (z + b))) (massShellMeasure m hm) := fun μ =>
    (integrable_dipole_shellMap_pd m hm G f Λ l a b' μ (z + b)).const_mul _
  rw [integral_finsetSum Finset.univ fun μ _ => hint_μ μ]
  exact Finset.sum_congr rfl fun μ _ => integral_const_mul _ _

private theorem approxPerturbation_pullback_cancel_far (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) (z : Fin 4 → ℝ) (hz : 2 < lorentzInner z z)
    (a b' : Fin 4) :
    let Λ := sl2c_to_lorentz g.2
    let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
    let f' := poincareActTestFn g⁻¹ f
    let φ := MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ)
    (∑ μ : Fin 4, b μ * ∫ p : PauliJordan.Momentum, monopoleWeight m hm G f' p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z ∂(massShellMeasure m hm)) +
      (∑ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
        ∫ p : PauliJordan.Momentum, dipoleWeight m hm G f l p *
          pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z
          ∂(massShellMeasure m hm)) =
      dipoleApprox m hm G f' z a b' := by
  intro Λ b f' φ
  have hmp : MeasurePreserving φ (massShellMeasure m hm) (massShellMeasure m hm) :=
    MassShellLorentz.measurePreserving_shellMap m hm (MassShellLorentz.transposeLorentz Λ)
  have hemb := (MassShellLorentz.shellHomeomorph m hm
    (MassShellLorentz.transposeLorentz Λ)).measurableEmbedding
  have hm_cont : Continuous (monopoleWeight m hm G f') := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f').norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f' p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f' M; ⟨C, hC0, fun p => (hC p).1⟩
  have hm_sub : ∀ μ : Fin 4, (∫ p, monopoleWeight m hm G f' p *
      pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z ∂(massShellMeasure m hm)) =
      ∫ p, monopoleWeight m hm G f p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z
        ∂(massShellMeasure m hm) := fun μ => by
    rw [← hmp.integral_comp hemb (fun p' => monopoleWeight m hm G f' p' *
      pd μ (fun w => smoothH0 (modeVelocity4 m hm p') w a b') z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [φ, f']
    rw [monopoleWeight_poincareInv_shellMap m hm G g f p]
  simp_rw [hm_sub]
  have hm_cont_f : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec_f : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hM_int : ∀ μ : Fin 4, Integrable (fun p => b μ * (monopoleWeight m hm G f p *
      pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z))
      (massShellMeasure m hm) := fun μ =>
    (integrable_weight_mul_temperate_lorentz m hm hm_cont_f hm_dec_f
      (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b') μ) Λ z).const_mul (b μ)
  have hD_int : ∀ (l : Fin 3) (μ : Fin 4), Integrable (fun p => (Λ⁻¹).val μ l.succ *
      (dipoleWeight m hm G f l p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z))
      (massShellMeasure m hm) := fun l μ =>
    (integrable_dipole_shellMap_pd m hm G f Λ l a b' μ z).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun μ _ => hM_int μ]
  have hD_sum : ∑ l : Fin 3, ∑ μ : Fin 4, ∫ p, (Λ⁻¹).val μ l.succ *
      (dipoleWeight m hm G f l p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z)
      ∂(massShellMeasure m hm) =
      ∫ p, ∑ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
        (dipoleWeight m hm G f l p *
          pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z)
      ∂(massShellMeasure m hm) := by
    have h1 : ∀ l : Fin 3, ∑ μ : Fin 4, ∫ p, (Λ⁻¹).val μ l.succ *
        (dipoleWeight m hm G f l p *
          pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z)
        ∂(massShellMeasure m hm) =
        ∫ p, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
          (dipoleWeight m hm G f l p *
            pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z)
        ∂(massShellMeasure m hm) := fun l =>
      (integral_finsetSum Finset.univ fun μ _ => hD_int l μ).symm
    simp_rw [h1]
    exact (integral_finsetSum Finset.univ fun l _ =>
      integrable_finsetSum Finset.univ fun μ _ => hD_int l μ).symm
  rw [hD_sum, ← integral_add
    (integrable_finsetSum Finset.univ fun μ _ => hM_int μ)
    (integrable_finsetSum Finset.univ fun l _ =>
      integrable_finsetSum Finset.univ fun μ _ => hD_int l μ)]
  have hR : dipoleApprox m hm G f' z a b' =
      ∫ p, ∑ k : Fin 3, dipoleWeight m hm G f' k (φ p) *
        pd k.succ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z
      ∂(massShellMeasure m hm) := by
    have hdf'_c : ∀ k : Fin 3, Continuous (dipoleWeight m hm G f' k) := fun k => by
      unfold dipoleWeight
      let gs := massShellRestrictionSchwartz m hm f'
      have hfg : massShellRestrictionFn m hm f' = ⇑gs :=
        funext fun p => (massShellRestrictionSchwartz_eq m hm f' p).symm
      rw [hfg]
      exact continuous_const.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp gs.continuous).mul
          ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
    have hdf'_d : ∀ k : Fin 3, ∀ M, ∃ C ≥ 0, ∀ p,
        (1 + ‖p‖) ^ M * |dipoleWeight m hm G f' k p| ≤ C := fun k M =>
      let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f' M; ⟨C, hC0, fun p => (hC p).2 k⟩
    unfold dipoleApprox; simp only [Matrix.of_apply, smoothDipoleH0]
    rw [← integral_finsetSum Finset.univ fun k _ =>
      integrable_weight_mul_temperate m hm (hdf'_c k) (hdf'_d k)
        (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b') k.succ) z]
    exact (hmp.integral_comp hemb (fun p' => ∑ k : Fin 3, dipoleWeight m hm G f' k p' *
      pd k.succ (fun w => smoothH0 (modeVelocity4 m hm p') w a b') z)).symm
  rw [hR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hstat := smoothH0_static_along_modeVelocity m hm (φ p) z hz a b'
  have hdip := dipoleWeight_poincareInv_shellMap m hm G g f p
  have hM_pt : ∑ μ : Fin 4, b μ * (monopoleWeight m hm G f p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z) =
      ∑ k : Fin 3, monopoleWeight m hm G f p *
        (b k.succ + b 0 * ((φ p) k / onShellEnergy m hm (φ p))) *
        pd k.succ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z := by
    rw [Fin.sum_univ_succ, hstat, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hD_pt : ∀ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ * (dipoleWeight m hm G f l p *
        pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z) =
      ∑ k : Fin 3, ((Λ⁻¹).val k.succ l.succ +
          (Λ⁻¹).val 0 l.succ * ((φ p) k / onShellEnergy m hm (φ p))) *
        dipoleWeight m hm G f l p *
        pd k.succ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z := fun l => by
    rw [Fin.sum_univ_succ, hstat, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  dsimp only
  rw [hM_pt]
  simp_rw [hD_pt]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hdk := hdip k
  dsimp only at hdk
  rw [hdk, add_mul, Finset.sum_mul]

private theorem approxPerturbation_pullback_diff_zero (m : ℝ) (hm : 0 < m) (G : ℝ)
    (f : SchwartzSpace4) (g : PoincareCover) :
    let f' := poincareActTestFn g⁻¹ f
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Fin 2 → ℝ) (a b' : Fin 4),
      |LinearizedAreaIdentity.pullbackPerturbation g (approxPerturbation m hm G f)
          (LinearizedAreaIdentity.stdEdgeParam 0 y) a b' -
        approxPerturbation m hm G f' (LinearizedAreaIdentity.stdEdgeParam 0 y) a b'| ≤
        C / (1 + ‖y‖) ^ 3 := by
  intro f'
  let Λ := sl2c_to_lorentz g.2
  let b : Fin 4 → ℝ := (Λ⁻¹).val *ᵥ g.1
  let B : ℝ := ‖b‖
  have hB : 0 ≤ B := norm_nonneg b
  have hm_cont : Continuous (monopoleWeight m hm G f') := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f').norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f' p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f' M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ l : Fin 3, Continuous (dipoleWeight m hm G f l) := fun l => by
    unfold dipoleWeight
    let gs := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑gs :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp gs.continuous).mul
        ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ l : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f l p| ≤ C := fun l M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 l⟩
  have hper : ∀ a b' : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
      |LinearizedAreaIdentity.pullbackPerturbation g (approxPerturbation m hm G f)
          (LinearizedAreaIdentity.stdEdgeParam 0 y) a b' -
        approxPerturbation m hm G f' (LinearizedAreaIdentity.stdEdgeParam 0 y) a b'| ≤
        C / (1 + ‖y‖) ^ 3 := fun a b' => by
    let φ : PauliJordan.Momentum → PauliJordan.Momentum :=
      MassShellLorentz.shellMap m (MassShellLorentz.transposeLorentz Λ)
    obtain ⟨Nm, Cm, hCm0, hmvt2⟩ := temperate_hom_mvt_2
      (smoothH0_pair_hasTemperateGrowth a b') (smoothH0_hom a b') B hB
    have hd_mvt := fun μ : Fin 4 => temperate_hom_mvt_1
      (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b') μ)
      (hom_inv_pow_pd (smoothH0_pair_hasTemperateGrowth a b') (smoothH0_hom a b') μ) B hB
    choose Nd Cd hCd0 hmvt1 using hd_mvt
    let A : ℝ := 1 + (1 + 1 / m)
    obtain ⟨K_inv, hKi0, hLu_all⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Fin 4 → ℝ, ‖(Λ⁻¹).val *ᵥ u‖ ≤ K * ‖u‖ :=
      ⟨∑ i : Fin 4, ∑ j : Fin 4, |(Λ⁻¹).val i j|,
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
        lorentz_inv_mulVec_norm_le Λ⟩
    let A' : ℝ := 1 + K_inv * (1 + 1 / m)
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    have hA'0 : 0 ≤ A' := by dsimp only [A']; positivity
    let I_m : ℝ := ∫ p : PauliJordan.Momentum,
      |monopoleWeight m hm G f' p| * (1 + ‖p‖) ^ Nm ∂(massShellMeasure m hm)
    let I_d : Fin 3 → Fin 4 → ℝ := fun l μ => ∫ p : PauliJordan.Momentum,
      |dipoleWeight m hm G f l p| * (1 + ‖p‖) ^ Nd μ ∂(massShellMeasure m hm)
    let C_far : ℝ := Cm * A ^ Nm * I_m +
      ∑ l : Fin 3, ∑ μ : Fin 4, |(Λ⁻¹).val μ l.succ| * (Cd μ * A' ^ Nd μ * I_d l μ)
    have hCfar0 : 0 ≤ C_far := add_nonneg
      (mul_nonneg (mul_nonneg hCm0 (pow_nonneg hA0 Nm)) (integral_nonneg fun _ => by positivity))
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun μ _ =>
        mul_nonneg (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hCd0 μ) (pow_nonneg hA'0 (Nd μ)))
            (integral_nonneg fun _ => by positivity)))
    have hdiff_cont : Continuous (fun y : Fin 2 → ℝ =>
        |LinearizedAreaIdentity.pullbackPerturbation g (approxPerturbation m hm G f)
            (LinearizedAreaIdentity.stdEdgeParam 0 y) a b' -
          approxPerturbation m hm G f' (LinearizedAreaIdentity.stdEdgeParam 0 y) a b'|) := by
      have hsmA : ∀ q : SchwartzSpace4, Smooth Set.univ (approxPerturbation m hm G q) := fun q i j => by
        have hmc : Continuous (monopoleWeight m hm G q) := by
          unfold monopoleWeight
          exact continuous_const.mul ((massShellRestrictionFn_continuous m hm q).norm.pow 2)
        have hmd : ∀ M, ∃ C ≥ 0, ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G q p| ≤ C :=
          fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G q M; ⟨C, hC0, fun p => (hC p).1⟩
        have hdc : ∀ l : Fin 3, Continuous (dipoleWeight m hm G q l) := fun l => by
          unfold dipoleWeight
          let gs := massShellRestrictionSchwartz m hm q
          have hfg : massShellRestrictionFn m hm q = ⇑gs :=
            funext fun p => (massShellRestrictionSchwartz_eq m hm q p).symm
          rw [hfg]
          exact continuous_const.mul (Complex.continuous_im.comp
            ((Complex.continuous_conj.comp gs.continuous).mul
              ((gs.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
        have hdd : ∀ l : Fin 3, ∀ M, ∃ C ≥ 0, ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G q l p| ≤ C :=
          fun l M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G q M; ⟨C, hC0, fun p => (hC p).2 l⟩
        change ContDiffOn ℝ ∞ (fun x =>
          (∫ p, monopoleWeight m hm G q p * smoothH0 (modeVelocity4 m hm p) x i j
            ∂(massShellMeasure m hm)) +
          ∑ l : Fin 3, ∫ p, dipoleWeight m hm G q l p *
            pd l.succ (fun w => smoothH0 (modeVelocity4 m hm p) w i j) x
            ∂(massShellMeasure m hm)) Set.univ
        exact ((contDiff_and_pd_parametric_integral m hm hmc hmd
          (smoothH0_pair_hasTemperateGrowth i j)).1.add (ContDiff.sum fun l _ =>
            (contDiff_and_pd_parametric_integral m hm (hdc l) (hdd l)
              (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth i j) l.succ)).1)).contDiffOn
      have hstd_c : Continuous (LinearizedAreaIdentity.stdEdgeParam 0) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_apply 0
          · exact continuous_apply 1
      have h1 := (contDiffOn_univ.mp (smooth_pullbackPerturbation_univ g (hsmA f) a b')).continuous.comp
        hstd_c
      have h2 := (contDiffOn_univ.mp (hsmA f' a b')).continuous.comp hstd_c
      exact (h1.sub h2).abs
    obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) 2).exists_bound_of_continuousOn
      hdiff_cont.continuousOn
    let C_tot : ℝ := max C_far (max B0 0 * (3 : ℝ) ^ 3)
    refine ⟨C_tot, le_trans hCfar0 (le_max_left _ _), fun y => ?_⟩
    by_cases hy2 : ‖y‖ ≤ 2
    · have hmem : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy2
      have hbd := hB0 y hmem
      rw [Real.norm_eq_abs, abs_abs] at hbd
      have h1y3 : (1 + ‖y‖) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      rw [le_div_iff₀ (by positivity : 0 < (1 + ‖y‖) ^ 3)]
      calc _ ≤ max B0 0 * (3 : ℝ) ^ 3 :=
            mul_le_mul (hbd.trans (le_max_left _ _)) h1y3 (by positivity) (le_max_right _ _)
        _ ≤ C_tot := le_max_right _ _
    · push Not at hy2
      set z := LinearizedAreaIdentity.stdEdgeParam 0 y
      have hz_gt2 : 2 < lorentzInner z z := by
        have hli : lorentzInner z z = y 0 ^ 2 + y 1 ^ 2 := by
          simp only [z, lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec,
            Matrix.diagonal_apply, Fin.sum_univ_four, LinearizedAreaIdentity.stdEdgeParam,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          norm_num; ring
        have hmax : ‖y‖ ≤ max |y 0| |y 1| :=
          (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr fun i => by
            fin_cases i
            · simpa [Real.norm_eq_abs] using le_max_left |y 0| |y 1|
            · simpa [Real.norm_eq_abs] using le_max_right |y 0| |y 1|
        have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hmax 2
        have h4 : (4 : ℝ) < ‖y‖ ^ 2 := by nlinarith
        rw [hli]
        rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 1)]
        · rw [hm, sq_abs] at hsq; linarith [sq_nonneg (y 0)]
      have hpb_split : LinearizedAreaIdentity.pullbackPerturbation g
          (approxPerturbation m hm G f) z a b' =
          monopoleApprox m hm G f' (z + b) a b' +
          ∑ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
            ∫ p : PauliJordan.Momentum,
              dipoleWeight m hm G f l p *
                pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') (z + b)
              ∂(massShellMeasure m hm) := by
        have hadd : LinearizedAreaIdentity.pullbackPerturbation g
            (approxPerturbation m hm G f) z a b' =
            LinearizedAreaIdentity.pullbackPerturbation g (monopoleApprox m hm G f) z a b' +
            LinearizedAreaIdentity.pullbackPerturbation g (dipoleApprox m hm G f) z a b' := by
          simp only [LinearizedAreaIdentity.pullbackPerturbation, approxPerturbation,
            Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
        rw [hadd, pullbackPerturbation_monopoleApprox_eq m hm G f g z,
          pullbackPerturbation_dipoleApprox_eq m hm G f g z a b']
      have hrem_m : |monopoleApprox m hm G f' (z + b) a b' - monopoleApprox m hm G f' z a b' -
          ∑ μ : Fin 4, b μ * ∫ p : PauliJordan.Momentum,
            monopoleWeight m hm G f' p * pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z
            ∂(massShellMeasure m hm)| ≤ Cm * A ^ Nm * I_m / (1 + ‖y‖) ^ 3 := by
        have hi1 := integrable_weight_mul_temperate m hm hm_cont hm_dec
          (smoothH0_pair_hasTemperateGrowth a b') (z + b)
        have hi2 := integrable_weight_mul_temperate m hm hm_cont hm_dec
          (smoothH0_pair_hasTemperateGrowth a b') z
        have hi3 : ∀ μ : Fin 4, Integrable (fun p => b μ * (monopoleWeight m hm G f' p *
            pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z))
            (massShellMeasure m hm) := fun μ =>
          (integrable_weight_mul_temperate m hm hm_cont hm_dec
            (hasTemperateGrowth_pd_pair (smoothH0_pair_hasTemperateGrowth a b') μ) z).const_mul _
        have hi12 : Integrable (fun p => monopoleWeight m hm G f' p *
            smoothH0 (modeVelocity4 m hm p) (z + b) a b' -
          monopoleWeight m hm G f' p * smoothH0 (modeVelocity4 m hm p) z a b')
          (massShellMeasure m hm) := hi1.sub hi2
        have hcomb : monopoleApprox m hm G f' (z + b) a b' - monopoleApprox m hm G f' z a b' -
            ∑ μ : Fin 4, b μ * ∫ p, monopoleWeight m hm G f' p *
              pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z ∂(massShellMeasure m hm) =
            ∫ p, monopoleWeight m hm G f' p *
              (smoothH0 (modeVelocity4 m hm p) (z + b) a b' -
                smoothH0 (modeVelocity4 m hm p) z a b' -
                ∑ μ : Fin 4, b μ * pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z)
              ∂(massShellMeasure m hm) := by
          unfold monopoleApprox; simp only [Matrix.of_apply]
          simp_rw [← integral_const_mul]
          rw [← integral_finsetSum Finset.univ fun μ _ => hi3 μ,
            ← integral_sub hi1 hi2,
            ← integral_sub hi12 (integrable_finsetSum Finset.univ fun μ _ => hi3 μ)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          dsimp only
          have h1 : ∑ x : Fin 4, b x * (monopoleWeight m hm G f' p *
              pd x (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z) =
              monopoleWeight m hm G f' p *
              ∑ x : Fin 4, b x * pd x (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1]; ring
        rw [hcomb]
        have hdom : Integrable (fun p : PauliJordan.Momentum =>
            (Cm * A ^ Nm / (1 + ‖y‖) ^ 3) * (|monopoleWeight m hm G f' p| * (1 + ‖p‖) ^ Nm))
            (massShellMeasure m hm) :=
          (integrable_poly_weight_massShell m hm hm_cont hm_dec Nm).const_mul _
        have hint_lhs : Integrable (fun p : PauliJordan.Momentum =>
            monopoleWeight m hm G f' p *
              (smoothH0 (modeVelocity4 m hm p) (z + b) a b' -
                smoothH0 (modeVelocity4 m hm p) z a b' -
                ∑ μ : Fin 4, b μ * pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z))
            (massShellMeasure m hm) := by
          refine (hi12.sub (integrable_finsetSum Finset.univ fun μ _ => hi3 μ)).congr
            (Filter.Eventually.of_forall fun p => ?_)
          dsimp only [Pi.sub_apply]
          have h1 : ∑ x : Fin 4, b x * (monopoleWeight m hm G f' p *
              pd x (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z) =
              monopoleWeight m hm G f' p *
              ∑ x : Fin 4, b x * pd x (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [h1]; ring
        calc |∫ p, _ ∂(massShellMeasure m hm)|
            ≤ ∫ p, |_| ∂(massShellMeasure m hm) := abs_integral_le_integral_abs
          _ ≤ ∫ p, (Cm * A ^ Nm / (1 + ‖y‖) ^ 3) *
                (|monopoleWeight m hm G f' p| * (1 + ‖p‖) ^ Nm) ∂(massShellMeasure m hm) := by
              refine integral_mono hint_lhs.abs hdom fun p => ?_
              rw [abs_mul]
              have hu : 1 + ‖modeVelocity4 m hm p‖ ≤ A * (1 + ‖p‖) := by
                have h1 := modeVelocity4_norm_le m hm p
                have h1p : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
                dsimp only [A]; linarith
              calc |monopoleWeight m hm G f' p| * |_|
                  ≤ |monopoleWeight m hm G f' p| *
                      (Cm * (1 + ‖modeVelocity4 m hm p‖) ^ Nm / (1 + ‖y‖) ^ 3) :=
                    mul_le_mul_of_nonneg_left (hmvt2 b le_rfl y (modeVelocity4 m hm p)) (abs_nonneg _)
                _ ≤ |monopoleWeight m hm G f' p| * (Cm * (A * (1 + ‖p‖)) ^ Nm / (1 + ‖y‖) ^ 3) := by
                    gcongr
                _ = _ := by rw [mul_pow]; ring
          _ = Cm * A ^ Nm * I_m / (1 + ‖y‖) ^ 3 := by
              rw [integral_const_mul]; dsimp only [I_m]; ring
      have hrem_d : ∀ (l : Fin 3) (μ : Fin 4),
          |(∫ p, dipoleWeight m hm G f l p *
              pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') (z + b)
              ∂(massShellMeasure m hm)) -
            (∫ p, dipoleWeight m hm G f l p *
              pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z
              ∂(massShellMeasure m hm))| ≤
            Cd μ * A' ^ Nd μ * I_d l μ / (1 + ‖y‖) ^ 3 := fun l μ => by
        have hint1 := integrable_dipole_shellMap_pd m hm G f Λ l a b' μ (z + b)
        have hint2 := integrable_dipole_shellMap_pd m hm G f Λ l a b' μ z
        rw [← integral_sub hint1 hint2]
        have hdom : Integrable (fun p : PauliJordan.Momentum =>
            (Cd μ * A' ^ Nd μ / (1 + ‖y‖) ^ 3) * (|dipoleWeight m hm G f l p| * (1 + ‖p‖) ^ Nd μ))
            (massShellMeasure m hm) :=
          (integrable_poly_weight_massShell m hm (hd_cont l) (hd_dec l) (Nd μ)).const_mul _
        calc |∫ p, _ ∂(massShellMeasure m hm)|
            ≤ ∫ p, |_| ∂(massShellMeasure m hm) := abs_integral_le_integral_abs
          _ ≤ ∫ p, (Cd μ * A' ^ Nd μ / (1 + ‖y‖) ^ 3) *
                (|dipoleWeight m hm G f l p| * (1 + ‖p‖) ^ Nd μ) ∂(massShellMeasure m hm) := by
              refine integral_mono (hint1.sub hint2).abs hdom fun p => ?_
              rw [← mul_sub, abs_mul]
              have hLu : ‖modeVelocity4 m hm (φ p)‖ ≤ K_inv * ‖modeVelocity4 m hm p‖ := by
                dsimp only [φ]; rw [modeVelocity4_shellMap m hm Λ p]
                exact hLu_all (modeVelocity4 m hm p)
              have hu' : 1 + ‖modeVelocity4 m hm (φ p)‖ ≤ A' * (1 + ‖p‖) := by
                have hm2 := mul_le_mul_of_nonneg_left (modeVelocity4_norm_le m hm p) hKi0
                have h1p : 1 ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
                dsimp only [A']; linarith
              have hpow' : (1 + ‖modeVelocity4 m hm (φ p)‖) ^ Nd μ ≤ (A' * (1 + ‖p‖)) ^ Nd μ :=
                pow_le_pow_left₀ (by positivity) hu' (Nd μ)
              calc |dipoleWeight m hm G f l p| * |_|
                  ≤ |dipoleWeight m hm G f l p| *
                      (Cd μ * (1 + ‖modeVelocity4 m hm (φ p)‖) ^ Nd μ / (1 + ‖y‖) ^ 3) :=
                    mul_le_mul_of_nonneg_left (hmvt1 μ b le_rfl y (modeVelocity4 m hm (φ p)))
                      (abs_nonneg _)
                _ ≤ |dipoleWeight m hm G f l p| *
                      (Cd μ * (A' * (1 + ‖p‖)) ^ Nd μ / (1 + ‖y‖) ^ 3) :=
                    mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (hCd0 μ))
                        (by positivity)) (abs_nonneg _)
                _ = _ := by rw [mul_pow]; ring
          _ = Cd μ * A' ^ Nd μ * I_d l μ / (1 + ‖y‖) ^ 3 := by
              rw [integral_const_mul]; dsimp only [I_d]; ring
      have hcancel := approxPerturbation_pullback_cancel_far m hm G f g z hz_gt2 a b'
      have hdecomp : LinearizedAreaIdentity.pullbackPerturbation g
          (approxPerturbation m hm G f) z a b' - approxPerturbation m hm G f' z a b' =
          (monopoleApprox m hm G f' (z + b) a b' - monopoleApprox m hm G f' z a b' -
            ∑ μ : Fin 4, b μ * ∫ p, monopoleWeight m hm G f' p *
              pd μ (fun w => smoothH0 (modeVelocity4 m hm p) w a b') z
              ∂(massShellMeasure m hm)) +
          ∑ l : Fin 3, ∑ μ : Fin 4, (Λ⁻¹).val μ l.succ *
            ((∫ p, dipoleWeight m hm G f l p *
                pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') (z + b)
                ∂(massShellMeasure m hm)) -
              (∫ p, dipoleWeight m hm G f l p *
                pd μ (fun w => smoothH0 (modeVelocity4 m hm (φ p)) w a b') z
                ∂(massShellMeasure m hm))) := by
        rw [hpb_split]
        change _ - (monopoleApprox m hm G f' z a b' + dipoleApprox m hm G f' z a b') = _
        rw [← hcancel]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      calc |(_ + ∑ l : Fin 3, ∑ μ : Fin 4, _)|
          ≤ |_| + ∑ l : Fin 3, ∑ μ : Fin 4, |(Λ⁻¹).val μ l.succ| * |_| := by
            refine (abs_add_le _ _).trans (add_le_add le_rfl
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_))))
            rw [abs_mul]
        _ ≤ Cm * A ^ Nm * I_m / (1 + ‖y‖) ^ 3 +
              ∑ l : Fin 3, ∑ μ : Fin 4,
                |(Λ⁻¹).val μ l.succ| * (Cd μ * A' ^ Nd μ * I_d l μ / (1 + ‖y‖) ^ 3) :=
            add_le_add hrem_m (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun μ _ =>
              mul_le_mul_of_nonneg_left (hrem_d l μ) (abs_nonneg _))
        _ = C_far / (1 + ‖y‖) ^ 3 := by
            simp_rw [← mul_div_assoc, ← Finset.sum_div]; dsimp only [C_far]; ring
        _ ≤ C_tot / (1 + ‖y‖) ^ 3 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  choose Cab hCab0 hCab using hper
  refine ⟨∑ a : Fin 4, ∑ b' : Fin 4, Cab a b',
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCab0 _ _, fun y a b' => ?_⟩
  have hle : Cab a b' ≤ ∑ a' : Fin 4, ∑ b'' : Fin 4, Cab a' b'' :=
    le_trans (Finset.single_le_sum (f := fun b'' => Cab a b'')
        (fun _ _ => hCab0 a _) (Finset.mem_univ b'))
      (Finset.single_le_sum (f := fun a' => ∑ b'' : Fin 4, Cab a' b'')
        (fun _ _ => Finset.sum_nonneg fun _ _ => hCab0 _ _) (Finset.mem_univ a))
  exact (hCab a b' y).trans (div_le_div_of_nonneg_right hle (by positivity))

end PrivatePoincareApproxShift

section MainTheorems

theorem convergentAreaGauge_smooth
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) (a : Fin 4) :
    ContDiff ℝ ∞ (fun x => convergentAreaGauge m hm G f x a) := by
  have heq : (fun x => convergentAreaGauge m hm G f x a) =
      fun x =>
        (∫ p : PauliJordan.Momentum,
          monopoleWeight m hm G f p * smoothUnitMassGauge (modeVelocity4 m hm p) x a
          ∂(massShellMeasure m hm)) +
        ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f j p * smoothDipoleGauge (modeVelocity4 m hm p) j.succ x a
          ∂(massShellMeasure m hm) :=
    funext fun x => convergentAreaGauge_eq_sum_integrals m hm G f x a
  rw [heq]
  have hm_cont : Continuous (monopoleWeight m hm G f) := by
    unfold monopoleWeight
    exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
  have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C :=
    fun M => let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let g := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑g :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp g.continuous).mul
        ((g.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  refine (contDiff_and_pd_parametric_integral m hm hm_cont hm_dec
    (smoothUnitMassGauge_pair_hasTemperateGrowth a)).1.add (ContDiff.sum fun j _ => ?_)
  exact (contDiff_and_pd_parametric_integral m hm (hd_cont j) (hd_dec j)
    (smoothDipoleGauge_pair_hasTemperateGrowth j.succ a)).1

theorem convergentAreaSolution_linearized_einstein
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    (∀ (x : MinkowskiSpace) (a b c d : Fin 4),
      linRiemann (convergentAreaSolution m hm G f) a b c d x =
        linRiemann (LinearizedEinsteinExistence.gravitySolution m hm G f) a b c d x) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (convergentAreaSolution m hm G f) a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  have hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => convergentAreaGauge m hm G f x a) :=
    convergentAreaGauge_smooth m hm G f
  have hgrav_sm : Smooth Set.univ (LinearizedEinsteinExistence.gravitySolution m hm G f) :=
    (LinearizedEinsteinExistence.gravitySolution_smooth_and_symm m hm G f).1
  have hpg_sm : Smooth Set.univ (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) :=
    smooth_pureGauge hξ
  constructor
  · intro x a b c d
    unfold convergentAreaSolution LinearizedAreaIdentity.gaugeTransform
    rw [linRiemann_add hgrav_sm hpg_sm,
      (EntropyAreaControls.linRiemann_pureGauge_eq_zero hξ x).2.1 a b c d, add_zero]
  · intro x a b
    unfold convergentAreaSolution LinearizedAreaIdentity.gaugeTransform
    rw [linEinstein_add hgrav_sm hpg_sm,
      (EntropyAreaControls.linRiemann_pureGauge_eq_zero hξ x).2.2.2.2 a b, add_zero,
      LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm G f x a b]
    rfl

theorem convergentAreaSolution_convergentArea
    (m : ℝ) (hm : 0 < m) (G : ℝ) (f : SchwartzSpace4) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      (convergentAreaSolution m hm G f) := by
  sorry

theorem convergentAreaSolution_araki_area_balance
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      (convergentAreaSolution m hm G f) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g))
        (LinearizedAreaIdentity.areaAccel (convergentAreaSolution m hm G f) g s) s ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          (convergentAreaSolution m hm G f) g)) s / (4 * G) = 0) := by
  have hconv := convergentAreaSolution_convergentArea m hm G f
  have hEin := (convergentAreaSolution_linearized_einstein m hm G f).2
  exact ⟨hconv,
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_convergent_area_iff_linearized_einstein
      hm hG hconv f).mpr hEin⟩

theorem convergentAreaSolution_not_harmonic_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    (∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      0 < lorenzDiv (convergentAreaSolution m hm G f) 1 ![0, R, 0, 0]) ∧
    ¬ (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv (convergentAreaSolution m hm G f) μ x = 0) := by
  have hL2_pos : 0 < ∫ p : PauliJordan.Momentum,
      ‖massShellRestrictionFn m hm f p‖ ^ 2 ∂(massShellMeasure m hm) := by
    have hcont : Continuous (fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) :=
      (massShellRestrictionFn_continuous m hm f).norm.pow 2
    have hnn : ∀ p : PauliJordan.Momentum, 0 ≤ ‖massShellRestrictionFn m hm f p‖ ^ 2 :=
      fun p => sq_nonneg _
    have hint : Integrable (fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) (massShellMeasure m hm) := by
      have hm_cont : Continuous (monopoleWeight m hm 1 f) := by
        unfold monopoleWeight
        exact continuous_const.mul hcont
      have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm 1 f p| ≤ C := fun M =>
        let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm 1 f M; ⟨C, hC0, fun p => (hC p).1⟩
      have h1 := integrable_poly_weight_massShell m hm hm_cont hm_dec 0
      have heq : (fun p : PauliJordan.Momentum => ‖massShellRestrictionFn m hm f p‖ ^ 2) =
          fun p => (2 * Real.pi * m)⁻¹ *
            (|monopoleWeight m hm 1 f p| * (1 + ‖p‖) ^ 0) := by
        funext p
        unfold monopoleWeight
        rw [pow_zero, mul_one, mul_one, abs_of_nonneg (by positivity)]
        field_simp [Real.pi_pos.ne', hm.ne']
      rw [heq]
      exact h1.const_mul _
    have hne : ∃ p : PauliJordan.Momentum, massShellRestrictionFn m hm f p ≠ 0 := by
      by_contra hall
      push Not at hall
      have hw0 : ClassicalWaveModularEnergy.classicalWave m hm f = fun _ => 0 := by
        funext z
        unfold ClassicalWaveModularEnergy.classicalWave
          ClassicalWaveModularEnergy.classicalWaveFourier
        simp [hall]
      obtain ⟨x, hx⟩ := hE
      have hT0 : ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0 = 0 := by
        unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy
          scalarKinetic ClassicalWaveModularEnergy.classicalMassPotential
        rw [hw0]
        simp [pd_const]
      linarith
    obtain ⟨p₀, hp₀⟩ := hne
    have hopen : IsOpen (Function.support fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) :=
      isOpen_ne_fun hcont continuous_const
    have hsupp_vol : 0 < volume (Function.support fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) :=
      hopen.measure_pos volume ⟨p₀, pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₀)⟩
    have hsupp_ms : 0 < massShellMeasure m hm (Function.support fun p : PauliJordan.Momentum =>
        ‖massShellRestrictionFn m hm f p‖ ^ 2) := by
      unfold massShellMeasure
      rw [MeasureTheory.withDensity_apply _ hopen.measurableSet]
      refine (MeasureTheory.lintegral_pos_iff_support
        (Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
          (onShellEnergy_contDiff m hm).continuous.measurable)))).mpr ?_
      have hsupp_eq : Function.support (fun x : PauliJordan.Momentum =>
          ENNReal.ofReal
            (((fun _ : PauliJordan.Momentum => (1 : ℝ)) /
              ((fun _ : PauliJordan.Momentum => (2 : ℝ)) * onShellEnergy m hm)) x)) =
          Set.univ := by
        ext p
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact (ENNReal.ofReal_pos.mpr (massShellDensity_pos m hm p)).ne'
      rw [hsupp_eq, MeasureTheory.Measure.restrict_apply_univ]
      exact hsupp_vol
    exact (integral_pos_iff_support_of_nonneg hnn hint).mpr hsupp_ms
  let Cmono : ℝ := 16 * Real.pi * G * m *
    ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ^ 2 ∂(massShellMeasure m hm)
  have hCmono_pos : 0 < Cmono := by positivity
  have hd_cont : ∀ j : Fin 3, Continuous (dipoleWeight m hm G f j) := fun j => by
    unfold dipoleWeight
    let g := massShellRestrictionSchwartz m hm f
    have hfg : massShellRestrictionFn m hm f = ⇑g :=
      funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
    rw [hfg]
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp g.continuous).mul
        ((g.smooth'.continuous_fderiv (by simp)).clm_apply continuous_const)))
  have hd_dec : ∀ j : Fin 3, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, (1 + ‖p‖) ^ M * |dipoleWeight m hm G f j p| ≤ C := fun j M =>
    let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).2 j⟩
  let A : ℝ := 1 + (1 + 1 / m)
  have hA_pos : 0 < A := by positivity
  let Cdip : ℝ := ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
    64 * A ^ 3 * (|dipoleWeight m hm G f j p| * (1 + ‖p‖) ^ 3) ∂(massShellMeasure m hm)
  have hCdip_nn : 0 ≤ Cdip := Finset.sum_nonneg fun j _ =>
    integral_nonneg fun p => by positivity
  have hR_bound : ∀ R : ℝ, max 2 (Cdip / Cmono) < R →
      0 < lorenzDiv (convergentAreaSolution m hm G f) 1 ![0, R, 0, 0] := by
    intro R hR
    have hR2 : 2 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hR_pos : 0 < R := by linarith
    have hR_ratio : Cdip / Cmono < R := lt_of_le_of_lt (le_max_right _ _) hR
    have hli_gt : 2 < lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) ![0, R, 0, 0] := by
      have : lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) ![0, R, 0, 0] = R ^ 2 := by
        simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
        ring
      rw [this]; nlinarith
    have hld_sol : lorenzDiv (convergentAreaSolution m hm G f) 1 ![0, R, 0, 0] =
        lorenzDiv (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) 1 ![0, R, 0, 0] := by
      have hgrav_sm := (LinearizedEinsteinExistence.gravitySolution_smooth_and_symm m hm G f).1
      have hpg_sm := smooth_pureGauge (convergentAreaGauge_smooth m hm G f)
      have htr_add : ∀ a : Fin 4,
          (fun y => traceReversed (convergentAreaSolution m hm G f) y a 1) =
            fun y => traceReversed (LinearizedEinsteinExistence.gravitySolution m hm G f) y a 1 +
              traceReversed (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) y a 1 := by
        intro a; funext y
        unfold convergentAreaSolution LinearizedAreaIdentity.gaugeTransform traceReversed
          metricTraceFlat
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        ring
      have htr_d : ∀ {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}, Smooth Set.univ h →
          ∀ a : Fin 4, DifferentiableAt ℝ (fun y => traceReversed h y a 1) ![0, R, 0, 0] := by
        intro h hh a
        unfold traceReversed metricTraceFlat
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact (hh.apply_differentiableAt isOpen_univ (mem_univ _) a 1).sub
          ((((differentiableAt_const _).mul (DifferentiableAt.fun_sum fun i _ =>
            DifferentiableAt.fun_sum fun j _ =>
              (differentiableAt_const _).mul (hh.apply_differentiableAt isOpen_univ
                (mem_univ _) i j)))).mul (differentiableAt_const _))
      have hadd : lorenzDiv (convergentAreaSolution m hm G f) 1 ![0, R, 0, 0] =
          lorenzDiv (LinearizedEinsteinExistence.gravitySolution m hm G f) 1 ![0, R, 0, 0] +
          lorenzDiv (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) 1 ![0, R, 0, 0] := by
        unfold lorenzDiv
        simp_rw [htr_add]
        have hpd : ∀ a ρ : Fin 4,
            pd ρ (fun y => traceReversed (LinearizedEinsteinExistence.gravitySolution m hm G f) y a 1 +
              traceReversed (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) y a 1)
              ![0, R, 0, 0] =
            pd ρ (fun y => traceReversed (LinearizedEinsteinExistence.gravitySolution m hm G f) y a 1)
              ![0, R, 0, 0] +
            pd ρ (fun y => traceReversed
              (LinearizedAreaIdentity.pureGauge (convergentAreaGauge m hm G f)) y a 1) ![0, R, 0, 0] :=
          fun a ρ => pd_add (htr_d hgrav_sm a) (htr_d hpg_sm a) ρ
        simp_rw [hpd, mul_add, Finset.sum_add_distrib]
      rw [hadd, LinearizedEinsteinExistence.gravitySolution_harmonic_gauge m hm G f ![0, R, 0, 0] 1,
        zero_add]
    rw [hld_sol, lorenzDiv_pureGauge_convergentAreaGauge_eq m hm G f 1 ![0, R, 0, 0]]
    have hmono_ge : Cmono / R ^ 2 ≤
        ∫ p : PauliJordan.Momentum, monopoleWeight m hm G f p *
          lorenzDiv (LinearizedAreaIdentity.pureGauge
            (smoothUnitMassGauge (modeVelocity4 m hm p))) 1 ![0, R, 0, 0]
          ∂(massShellMeasure m hm) := by
      have heq_m : ∀ p : PauliJordan.Momentum,
          lorenzDiv (LinearizedAreaIdentity.pureGauge
            (smoothUnitMassGauge (modeVelocity4 m hm p))) 1 ![0, R, 0, 0] =
            exactLorenzDiv (modeVelocity4 m hm p) ![0, R, 0, 0] 1 := fun p =>
        lorenzDiv_pureGauge_smoothUnitMassGauge_near (modeVelocity4 m hm p)
          (modeVelocity4_lorentzInner m hm p) ![0, R, 0, 0] hli_gt 1
      simp_rw [heq_m]
      have hpt_ge : ∀ p : PauliJordan.Momentum,
          (8 / R ^ 2) * monopoleWeight m hm G f p ≤
            monopoleWeight m hm G f p * exactLorenzDiv (modeVelocity4 m hm p) ![0, R, 0, 0] 1 := by
        intro p
        have hw_nn : 0 ≤ monopoleWeight m hm G f p := by unfold monopoleWeight; positivity
        have hval : exactLorenzDiv (modeVelocity4 m hm p) ![0, R, 0, 0] 1 =
            8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
              (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2) := by
          have hs_eq : lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) ![0, R, 0, 0] = R ^ 2 := by
            simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
            ring
          have hτ_eq : lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) (modeVelocity4 m hm p) =
              R * modeVelocity4 m hm p 1 := by
            simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
          unfold exactLorenzDiv
          rw [hs_eq, hτ_eq]
          have hrt : Real.sqrt (R ^ 2 + (R * modeVelocity4 m hm p 1) ^ 2) =
              R * Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) := by
            rw [show R ^ 2 + (R * modeVelocity4 m hm p 1) ^ 2 =
                R ^ 2 * (1 + modeVelocity4 m hm p 1 ^ 2) by ring,
              Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
          rw [hrt]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiMat, Matrix.of_apply,
            minkowskiDiag, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true, one_mul]
          field_simp [hR_pos.ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 1 + modeVelocity4 m hm p 1 ^ 2)).ne']
        rw [hval, mul_comm (8 / R ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hrt_pos : 0 < Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) := by positivity
        have hge : Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) ≤
            1 + 2 * modeVelocity4 m hm p 1 ^ 2 := by
          have hsq : 1 + modeVelocity4 m hm p 1 ^ 2 ≤
              (1 + 2 * modeVelocity4 m hm p 1 ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (modeVelocity4 m hm p 1)]
          calc Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2)
              ≤ Real.sqrt ((1 + 2 * modeVelocity4 m hm p 1 ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 + 2 * modeVelocity4 m hm p 1 ^ 2 := Real.sqrt_sq (by positivity)
        rw [div_le_div_iff₀ (pow_pos hR_pos 2) (mul_pos hrt_pos (pow_pos hR_pos 2))]
        nlinarith [pow_pos hR_pos 2]
      have hm_cont : Continuous (monopoleWeight m hm G f) := by
        unfold monopoleWeight
        exact continuous_const.mul ((massShellRestrictionFn_continuous m hm f).norm.pow 2)
      have hm_dec : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ p, (1 + ‖p‖) ^ M * |monopoleWeight m hm G f p| ≤ C := fun M =>
        let ⟨C, hC0, hC⟩ := weights_schwartz_decay m hm G f M; ⟨C, hC0, fun p => (hC p).1⟩
      have hint_lhs : Integrable (fun p : PauliJordan.Momentum =>
          (8 / R ^ 2) * monopoleWeight m hm G f p) (massShellMeasure m hm) := by
        refine ((integrable_poly_weight_massShell m hm hm_cont hm_dec 0).const_mul (8 / R ^ 2)).mono'
          (continuous_const.mul hm_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 / R ^ 2), pow_zero, mul_one]
      have hint_rhs : Integrable (fun p : PauliJordan.Momentum =>
          monopoleWeight m hm G f p * exactLorenzDiv (modeVelocity4 m hm p) ![0, R, 0, 0] 1)
          (massShellMeasure m hm) := by
        have hu1_cont : Continuous (fun p : PauliJordan.Momentum => modeVelocity4 m hm p 1) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg.div_const m
        have hex_eq : ∀ p : PauliJordan.Momentum,
            exactLorenzDiv (modeVelocity4 m hm p) ![0, R, 0, 0] 1 =
              8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
                (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2) := by
          intro p
          have hs_eq : lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) ![0, R, 0, 0] = R ^ 2 := by
            simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
            ring
          have hτ_eq : lorentzInner (![0, R, 0, 0] : Fin 4 → ℝ) (modeVelocity4 m hm p) =
              R * modeVelocity4 m hm p 1 := by
            simp [lorentzInner, minkowskiMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
          unfold exactLorenzDiv
          rw [hs_eq, hτ_eq]
          have hrt : Real.sqrt (R ^ 2 + (R * modeVelocity4 m hm p 1) ^ 2) =
              R * Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) := by
            rw [show R ^ 2 + (R * modeVelocity4 m hm p 1) ^ 2 =
                R ^ 2 * (1 + modeVelocity4 m hm p 1 ^ 2) by ring,
              Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
          rw [hrt]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, minkowskiMat, Matrix.of_apply,
            minkowskiDiag, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true, one_mul]
          field_simp [hR_pos.ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 1 + modeVelocity4 m hm p 1 ^ 2)).ne']
        simp_rw [hex_eq]
        have hcont_r : Continuous (fun p : PauliJordan.Momentum =>
            monopoleWeight m hm G f p *
              (8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
                (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2))) :=
          hm_cont.mul ((continuous_const.mul (continuous_const.add
            (continuous_const.mul (hu1_cont.pow 2)))).div
            ((Real.continuous_sqrt.comp (continuous_const.add (hu1_cont.pow 2))).mul continuous_const)
            fun p => (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos hR_pos 2)).ne')
        refine ((integrable_poly_weight_massShell m hm hm_cont hm_dec 2).const_mul
          (24 * A ^ 2 / R ^ 2)).mono' hcont_r.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (show 0 < 8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
            (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2) by positivity)]
        have hrt_ge1 : 1 ≤ Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg (modeVelocity4 m hm p 1)])
        have hu1_le : |modeVelocity4 m hm p 1| ≤ A * (1 + ‖p‖) := by
          have h1 : |modeVelocity4 m hm p 1| ≤ ‖modeVelocity4 m hm p‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (modeVelocity4 m hm p) 1
          have h2 := modeVelocity4_norm_le m hm p
          dsimp only [A]; nlinarith [norm_nonneg p]
        have hu1_sq : modeVelocity4 m hm p 1 ^ 2 ≤ A ^ 2 * (1 + ‖p‖) ^ 2 := by
          rw [← sq_abs (modeVelocity4 m hm p 1)]
          nlinarith [abs_nonneg (modeVelocity4 m hm p 1), hu1_le]
        have hfac : 8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
            (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2) ≤
            24 * A ^ 2 / R ^ 2 * (1 + ‖p‖) ^ 2 := by
          have hnum : 8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) ≤ 24 * A ^ 2 * (1 + ‖p‖) ^ 2 := by
            have hA1 : 1 ≤ A := by dsimp only [A]; linarith [one_div_pos.mpr hm]
            have h1le : 1 ≤ A ^ 2 * (1 + ‖p‖) ^ 2 :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ (by linarith [norm_nonneg p]))
            nlinarith [hu1_sq]
          calc 8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
                (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2)
              ≤ 24 * A ^ 2 * (1 + ‖p‖) ^ 2 / (1 * R ^ 2) :=
                div_le_div₀ (by positivity) hnum (by positivity)
                  (mul_le_mul_of_nonneg_right hrt_ge1 (pow_pos hR_pos 2).le)
            _ = 24 * A ^ 2 / R ^ 2 * (1 + ‖p‖) ^ 2 := by ring
        calc |monopoleWeight m hm G f p| *
              (8 * (1 + 2 * modeVelocity4 m hm p 1 ^ 2) /
                (Real.sqrt (1 + modeVelocity4 m hm p 1 ^ 2) * R ^ 2))
            ≤ |monopoleWeight m hm G f p| * (24 * A ^ 2 / R ^ 2 * (1 + ‖p‖) ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
          _ = 24 * A ^ 2 / R ^ 2 * (|monopoleWeight m hm G f p| * (1 + ‖p‖) ^ 2) := by ring
      have hmono_int := integral_mono hint_lhs hint_rhs hpt_ge
      rw [integral_const_mul] at hmono_int
      have hCmono_eq : Cmono / R ^ 2 = (8 / R ^ 2) *
          ∫ p : PauliJordan.Momentum, monopoleWeight m hm G f p ∂(massShellMeasure m hm) := by
        unfold monopoleWeight
        rw [integral_const_mul]
        dsimp only [Cmono]
        ring
      rwa [hCmono_eq]
    have hdip_le : |∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
          dipoleWeight m hm G f j p *
            lorenzDiv (LinearizedAreaIdentity.pureGauge
              (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) 1 ![0, R, 0, 0]
            ∂(massShellMeasure m hm)| ≤ Cdip / R ^ 3 := by
      have heq_d : ∀ (j : Fin 3) (p : PauliJordan.Momentum),
          lorenzDiv (LinearizedAreaIdentity.pureGauge
            (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) 1 ![0, R, 0, 0] =
            pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0] :=
        fun j p => lorenzDiv_pureGauge_smoothDipoleGauge_near (modeVelocity4 m hm p)
          (modeVelocity4_lorentzInner m hm p) j.succ ![0, R, 0, 0] hli_gt 1
      simp_rw [heq_d]
      calc |∑ j : Fin 3, ∫ p : PauliJordan.Momentum, dipoleWeight m hm G f j p *
              pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]
              ∂(massShellMeasure m hm)|
          ≤ ∑ j : Fin 3, |∫ p : PauliJordan.Momentum, dipoleWeight m hm G f j p *
              pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]
              ∂(massShellMeasure m hm)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 3, ∫ p : PauliJordan.Momentum, |dipoleWeight m hm G f j p *
              pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]|
              ∂(massShellMeasure m hm) :=
            Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
        _ ≤ ∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
              (1 / R ^ 3) * (64 * A ^ 3 * (|dipoleWeight m hm G f j p| * (1 + ‖p‖) ^ 3))
              ∂(massShellMeasure m hm) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hdom_int : Integrable (fun p : PauliJordan.Momentum =>
                (1 / R ^ 3) * (64 * A ^ 3 * (|dipoleWeight m hm G f j p| * (1 + ‖p‖) ^ 3)))
                (massShellMeasure m hm) :=
              ((integrable_poly_weight_massShell m hm (hd_cont j) (hd_dec j) 3).const_mul
                (64 * A ^ 3)).const_mul (1 / R ^ 3)
            have hpt : ∀ p : PauliJordan.Momentum,
                |dipoleWeight m hm G f j p *
                  pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]| ≤
                (1 / R ^ 3) * (64 * A ^ 3 * (|dipoleWeight m hm G f j p| * (1 + ‖p‖) ^ 3)) := by
              intro p
              rw [abs_mul]
              have hbd := exactLorenzDiv_dipole_bound (modeVelocity4 m hm p) j hR_pos
              have hu_le : 1 + ‖modeVelocity4 m hm p‖ ≤ A * (1 + ‖p‖) := by
                have h := modeVelocity4_norm_le m hm p
                dsimp only [A]; nlinarith [norm_nonneg p]
              have hpow : (1 + ‖modeVelocity4 m hm p‖) ^ 3 ≤ A ^ 3 * (1 + ‖p‖) ^ 3 := by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (by positivity) hu_le 3
              have hbd2 : |pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1)
                  ![0, R, 0, 0]| ≤ (1 / R ^ 3) * (64 * A ^ 3 * (1 + ‖p‖) ^ 3) := by
                calc |pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]|
                    ≤ 64 * (1 + ‖modeVelocity4 m hm p‖) ^ 3 / R ^ 3 := hbd
                  _ ≤ 64 * (A ^ 3 * (1 + ‖p‖) ^ 3) / R ^ 3 := by gcongr
                  _ = (1 / R ^ 3) * (64 * A ^ 3 * (1 + ‖p‖) ^ 3) := by ring
              calc |dipoleWeight m hm G f j p| *
                    |pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]|
                  ≤ |dipoleWeight m hm G f j p| *
                      ((1 / R ^ 3) * (64 * A ^ 3 * (1 + ‖p‖) ^ 3)) :=
                    mul_le_mul_of_nonneg_left hbd2 (abs_nonneg _)
                _ = (1 / R ^ 3) * (64 * A ^ 3 * (|dipoleWeight m hm G f j p| * (1 + ‖p‖) ^ 3)) := by
                    ring
            have hmeas : AEStronglyMeasurable (fun p : PauliJordan.Momentum =>
                |dipoleWeight m hm G f j p *
                  pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]|)
                (massShellMeasure m hm) := by
              simp_rw [← heq_d]
              have hu_cont : Continuous (modeVelocity4 m hm) := by
                refine continuous_pi fun μ => ?_
                fin_cases μ
                · exact (onShellEnergy_contDiff m hm).continuous.div_const m
                · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).neg.div_const m
                · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).neg.div_const m
                · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).neg.div_const m
              have hK_pd : ∀ a b : Fin 4, Function.HasTemperateGrowth
                  (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                    pd a (fun z => smoothDipoleGauge q.1 j.succ z b) q.2) := fun a b => by
                have hG := smoothDipoleGauge_pair_hasTemperateGrowth j.succ b
                have heq : (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                    pd a (fun z => smoothDipoleGauge q.1 j.succ z b) q.2) =
                    fun q => fderiv ℝ (fun r : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                      smoothDipoleGauge r.1 j.succ r.2 b) q (0, Pi.single a (1 : ℝ)) := by
                  funext q
                  have hcomp := (hG.1.differentiable (by simp) q).hasFDerivAt.comp q.2
                    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
                  change HasFDerivAt (fun z => smoothDipoleGauge q.1 j.succ z b) _ q.2 at hcomp
                  unfold pd; rw [hcomp.fderiv]; rfl
                rw [heq]
                exact hasTemperateGrowth_fderiv_apply hG (0, Pi.single a (1 : ℝ))
              have hpg_tg : ∀ a b : Fin 4, Function.HasTemperateGrowth
                  (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                    LinearizedAreaIdentity.pureGauge (smoothDipoleGauge q.1 j.succ) q.2 a b) :=
                fun a b => (hK_pd a b).add (hK_pd b a)
              have htr_tg : ∀ a : Fin 4, Function.HasTemperateGrowth
                  (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                    traceReversed (LinearizedAreaIdentity.pureGauge
                      (smoothDipoleGauge q.1 j.succ)) q.2 a 1) := fun a => by
                unfold traceReversed metricTraceFlat
                simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
                exact (hpg_tg a 1).sub
                  (((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul
                    (Function.HasTemperateGrowth.sum fun i _ =>
                      Function.HasTemperateGrowth.sum fun k _ =>
                        (Function.HasTemperateGrowth.const (minkowskiMat (d := 4) i k)).mul
                          (hpg_tg i k))).mul (Function.HasTemperateGrowth.const _))
              have hld_cont : Continuous (fun p : PauliJordan.Momentum =>
                  lorenzDiv (LinearizedAreaIdentity.pureGauge
                    (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) 1 ![0, R, 0, 0]) := by
                unfold lorenzDiv
                refine continuous_finsetSum Finset.univ fun a _ =>
                  continuous_finsetSum Finset.univ fun ρ _ => continuous_const.mul ?_
                have heq : (fun p : PauliJordan.Momentum =>
                    pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
                      (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) y a 1) ![0, R, 0, 0]) =
                    fun p => fderiv ℝ (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
                      traceReversed (LinearizedAreaIdentity.pureGauge
                        (smoothDipoleGauge q.1 j.succ)) q.2 a 1) (modeVelocity4 m hm p, ![0, R, 0, 0])
                      (0, Pi.single ρ (1 : ℝ)) := by
                  funext p
                  have hcomp := ((htr_tg a).1.differentiable (by simp)
                    (modeVelocity4 m hm p, ![0, R, 0, 0])).hasFDerivAt.comp ![0, R, 0, 0]
                    ((hasFDerivAt_const (modeVelocity4 m hm p) ![0, R, 0, 0]).prodMk
                      (hasFDerivAt_id ![0, R, 0, 0]))
                  change HasFDerivAt (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
                    (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) y a 1) _ ![0, R, 0, 0] at hcomp
                  unfold pd; rw [hcomp.fderiv]; rfl
                change Continuous (fun p : PauliJordan.Momentum =>
                  pd ρ (fun y => traceReversed (LinearizedAreaIdentity.pureGauge
                    (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) y a 1) ![0, R, 0, 0])
                rw [heq]
                exact (((htr_tg a).1.continuous_fderiv (by simp)).comp
                  (hu_cont.prodMk continuous_const)).clm_apply continuous_const
              exact ((hd_cont j).mul hld_cont).abs.aestronglyMeasurable
            have hlhs_int : Integrable (fun p : PauliJordan.Momentum =>
                |dipoleWeight m hm G f j p *
                  pd j.succ (fun z => exactLorenzDiv (modeVelocity4 m hm p) z 1) ![0, R, 0, 0]|)
                (massShellMeasure m hm) :=
              hdom_int.mono' hmeas (Filter.Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_abs]; exact hpt p)
            exact integral_mono hlhs_int hdom_int hpt
        _ = Cdip / R ^ 3 := by
            simp_rw [integral_const_mul (1 / R ^ 3)]
            rw [← Finset.mul_sum]
            dsimp only [Cdip]
            ring
    have hgt : Cdip / R ^ 3 < Cmono / R ^ 2 := by
      have hmul : Cdip < Cmono * R := (div_lt_iff₀ hCmono_pos).mp hR_ratio |> fun h => by linarith
      rw [div_lt_div_iff₀ (pow_pos hR_pos 3) (pow_pos hR_pos 2)]
      nlinarith [pow_pos hR_pos 2]
    have habs := neg_abs_le (∑ j : Fin 3, ∫ p : PauliJordan.Momentum,
      dipoleWeight m hm G f j p *
        lorenzDiv (LinearizedAreaIdentity.pureGauge
          (smoothDipoleGauge (modeVelocity4 m hm p) j.succ)) 1 ![0, R, 0, 0]
        ∂(massShellMeasure m hm))
    linarith
  refine ⟨⟨max 2 (Cdip / Cmono), hR_bound⟩, fun hharm => ?_⟩
  have hpos := hR_bound (max 2 (Cdip / Cmono) + 1) (by linarith)
  rw [hharm ![0, max 2 (Cdip / Cmono) + 1, 0, 0] 1] at hpos
  exact lt_irrefl 0 hpos

theorem compactGauge_gravitySolution_not_convergentArea
    {m G : ℝ} (hm : 0 < m) (hG : G ≠ 0) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0)
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ 1 (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
    ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ) := by
  have hgrav_not : ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedEinsteinExistence.gravitySolution m hm G f
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
    rcases lt_or_gt_of_ne hG with hG_neg | hG_pos
    · intro hint
      have hneg_int : Integrable (fun y : Fin 2 → ℝ =>
          LinearizedEinsteinExistence.gravitySolution m hm (-G) f
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
            LinearizedEinsteinExistence.gravitySolution m hm (-G) f
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
        have heq : (fun y : Fin 2 → ℝ =>
            LinearizedEinsteinExistence.gravitySolution m hm (-G) f
                (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
              LinearizedEinsteinExistence.gravitySolution m hm (-G) f
                (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) =
            fun y => -(LinearizedEinsteinExistence.gravitySolution m hm G f
                (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
              LinearizedEinsteinExistence.gravitySolution m hm G f
                (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
          funext y
          rw [gravitySolution_neg_G]
          simp only [Matrix.neg_apply]
          ring
        rw [heq]
        exact hint.neg
      exact (EntropyToGravityEndToEndChain.gravitySolution_not_convergentArea_of_nonzero_energy
        hm (neg_pos.mpr hG_neg) f hE).1 hneg_int
    · exact (EntropyToGravityEndToEndChain.gravitySolution_not_convergentArea_of_nonzero_energy
        hm hG_pos f hE).1
  have hpg_int := pureGauge_plane_trace_integrable_of_c1_compact hξ hsupp
  have hnot_int : ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.gaugeTransform
          (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
    intro hsum_int
    apply hgrav_not
    have heq : (fun y : Fin 2 → ℝ =>
        LinearizedEinsteinExistence.gravitySolution m hm G f
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
          LinearizedEinsteinExistence.gravitySolution m hm G f
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) =
        fun y =>
          (LinearizedAreaIdentity.gaugeTransform
              (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
            LinearizedAreaIdentity.gaugeTransform
              (LinearizedEinsteinExistence.gravitySolution m hm G f) ξ
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) -
          (LinearizedAreaIdentity.pureGauge ξ
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
            LinearizedAreaIdentity.pureGauge ξ
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) := by
      funext y
      simp only [LinearizedAreaIdentity.gaugeTransform, Matrix.add_apply]
      ring
    rw [heq]
    exact hsum_int.sub hpg_int
  refine ⟨hnot_int, fun hconv => hnot_int ?_⟩
  have h1 := hconv.plane_area_integrable 1 0
  rwa [pullbackPerturbation_one_eq] at h1

theorem convergentAreaGauge_not_compactSupport_of_nonzero_energy
    {m G : ℝ} (hm : 0 < m) (hG : G ≠ 0) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ¬ HasCompactSupport (convergentAreaGauge m hm G f) := by
  intro hsupp
  have hξ1 : ∀ a : Fin 4, ContDiff ℝ 1 (fun x => convergentAreaGauge m hm G f x a) := fun a =>
    (convergentAreaGauge_smooth m hm G f a).of_le (by simp)
  exact (compactGauge_gravitySolution_not_convergentArea hm hG f hE hξ1 hsupp).2
    (convergentAreaSolution_convergentArea m hm G f)

theorem convergentArea_nonzero_energy_area_unbounded_below
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (f : SchwartzSpace4)
    (hE : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) :
    ∃ g : PoincareCover,
      (∀ s : ℝ,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
      ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B := by
  obtain ⟨g, hg_pos⟩ := exists_frame_pos_second_deriv_wedgeArakiEntropy hm f hE
  have hbal :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_convergent_area_iff_linearized_einstein
      hm hG hh f).mpr hEin
  have hA''_eq : ∀ s : ℝ,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s =
        -(4 * G) * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s := by
    intro s
    have h0 := (hbal g s).2.2.2
    have h4G : (4 * G : ℝ) ≠ 0 := by positivity
    have hmul : deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
        (4 * G) =
        -deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s := by
      linarith
    have := (div_eq_iff h4G).mp hmul
    linarith
  have hA''_nonpos : ∀ s : ℝ,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0 := by
    intro s
    rw [hA''_eq s]
    have hS'' :=
      (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.2
    nlinarith
  have hA''_neg0 :
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 := by
    rw [hA''_eq 0]
    nlinarith
  have hA_diff : ∀ s : ℝ,
      DifferentiableAt ℝ (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g) s :=
    hasDerivAt_poincareFirstOrderArea_of_convergent hh g
  have hA'_diff : ∀ s : ℝ,
      DifferentiableAt ℝ (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s :=
    fun s => (hbal g s).2.2.1.differentiableAt
  exact ⟨g, hA''_nonpos, hA''_neg0,
    unbounded_below_of_strictly_concave_at_zero hA_diff hA'_diff hA''_nonpos hA''_neg0⟩

theorem localizedVacuumGW_convergentArea :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      LinearizedEinsteinExistence.localizedVacuumGW ∧
    (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv LinearizedEinsteinExistence.localizedVacuumGW μ x = 0) ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x = 0) := by
  obtain ⟨hadm_ex, hharm, _, hEin, hRiem⟩ :=
    LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible 1 one_pos 1
  have hadm := admissible_of_existence hadm_ex
  have hpb_expand : ∀ (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ),
      LinearizedAreaIdentity.pullbackPerturbation g
          LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g
          LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.stdEdgeParam s y) 3 3 =
      ∑ α : Fin 4, ∑ β : Fin 4,
        ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
          (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
        LinearizedEinsteinExistence.localizedVacuumGW
          (LinearizedAreaIdentity.poincareEdgeParam g s y) α β := by
    intro g s y
    unfold LinearizedAreaIdentity.pullbackPerturbation LinearizedAreaIdentity.poincareEdgeParam
      lorentzAction
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hpb_smooth (g : PoincareCover) := smooth_pullbackPerturbation_univ g hadm.smooth
  have hstd_cont (s : ℝ) : Continuous (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.stdEdgeParam s y) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
  have hconv : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      LinearizedEinsteinExistence.localizedVacuumGW := by
    refine ⟨hadm, ?_, ?_⟩
    · intro g s
      obtain ⟨C, hC0, hC⟩ := localizedVacuumGW_plane_uniform_bounds g s
      let M : ℝ := ∑ α : Fin 4, ∑ β : Fin 4,
        |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
          (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3|
      have hcont : Continuous (fun y : Fin 2 → ℝ =>
          LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam s y) 3 3) :=
        (((continuousOn_univ.mp (hpb_smooth g 2 2).continuousOn).comp (hstd_cont s)).add
          ((continuousOn_univ.mp (hpb_smooth g 3 3).continuousOn).comp (hstd_cont s)))
      refine (integrable_inv_one_add_norm_cube_fin2.const_mul (M * C)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, hpb_expand g s y]
      have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
      calc |∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g s y) α β|
          ≤ ∑ α : Fin 4, ∑ β : Fin 4,
              |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
              |LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g s y) α β| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ α : Fin 4, ∑ β : Fin 4,
              |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
              (C / (1 + ‖y‖) ^ 3) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
              mul_le_mul_of_nonneg_left (hC s ⟨by linarith, by linarith⟩ y α β).1 (abs_nonneg _)
        _ = M * C * (1 / (1 + ‖y‖) ^ 3) := by
            simp only [M, ← Finset.sum_mul]
            ring
    · intro g s₀
      obtain ⟨C, hC0, hC⟩ := localizedVacuumGW_plane_uniform_bounds g s₀
      let M : ℝ := ∑ α : Fin 4, ∑ β : Fin 4,
        |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
          (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3|
      let B : (Fin 2 → ℝ) → ℝ := fun y => M * C * (1 / (1 + ‖y‖) ^ 3)
      have hB_int : Integrable B := integrable_inv_one_add_norm_cube_fin2.const_mul (M * C)
      refine ⟨1, B, B, zero_lt_one, hB_int, hB_int, ?_, ?_⟩
      · intro s hs y
        have hfun : (fun τ => LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) =
            fun τ => ∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β :=
          funext fun τ => hpb_expand g τ y
        have hd : HasDerivAt (fun τ => ∑ α : Fin 4, ∑ β : Fin 4,
            ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
              (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
            LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β)
            (∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              deriv (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s) s := by
          refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_
          have h1 := (localizedVacuumGW_entry_s_derivs g y α β s).2.1
          rw [← h1.deriv] at h1
          exact h1.const_mul _
        rw [hfun, hd.deriv]
        calc |∑ α : Fin 4, ∑ β : Fin 4,
                ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
                deriv (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s|
            ≤ ∑ α : Fin 4, ∑ β : Fin 4,
                |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
                |deriv (fun τ => LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g τ y) α β) s| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
              rw [abs_mul]
          _ ≤ ∑ α : Fin 4, ∑ β : Fin 4,
                |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
                (C / (1 + ‖y‖) ^ 3) :=
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
                mul_le_mul_of_nonneg_left (hC s ⟨hs.1.le, hs.2.le⟩ y α β).2.1 (abs_nonneg _)
          _ = B y := by simp only [B, M, ← Finset.sum_mul]; ring
      · intro s hs y
        have hfun1 : (deriv fun τ => LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g
              LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) =
            fun τ => ∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              deriv (fun r => LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) τ := by
          funext τ
          have hfun0 : (fun r => LinearizedAreaIdentity.pullbackPerturbation g
                LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.stdEdgeParam r y) 2 2 +
              LinearizedAreaIdentity.pullbackPerturbation g
                LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.stdEdgeParam r y) 3 3) =
              fun r => ∑ α : Fin 4, ∑ β : Fin 4,
                ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
                LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g r y) α β :=
            funext fun r => hpb_expand g r y
          rw [hfun0]
          have hd : HasDerivAt (fun r => ∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g r y) α β)
              (∑ α : Fin 4, ∑ β : Fin 4,
                ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
                deriv (fun r => LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) τ) τ := by
            refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_
            have h1 := (localizedVacuumGW_entry_s_derivs g y α β τ).2.1
            rw [← h1.deriv] at h1
            exact h1.const_mul _
          exact hd.deriv
        have hd2 : HasDerivAt (fun τ => ∑ α : Fin 4, ∑ β : Fin 4,
            ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
              (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
            deriv (fun r => LinearizedEinsteinExistence.localizedVacuumGW
              (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) τ)
            (∑ α : Fin 4, ∑ β : Fin 4,
              ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
              deriv (deriv fun r => LinearizedEinsteinExistence.localizedVacuumGW
                (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) s) s := by
          refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_
          have h2 := (localizedVacuumGW_entry_s_derivs g y α β s).2.2
          rw [← h2.deriv] at h2
          exact h2.const_mul _
        rw [hfun1, hd2.deriv]
        calc |∑ α : Fin 4, ∑ β : Fin 4,
                ((sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3) *
                deriv (deriv fun r => LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) s|
            ≤ ∑ α : Fin 4, ∑ β : Fin 4,
                |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
                |deriv (deriv fun r => LinearizedEinsteinExistence.localizedVacuumGW
                  (LinearizedAreaIdentity.poincareEdgeParam g r y) α β) s| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
              rw [abs_mul]
          _ ≤ ∑ α : Fin 4, ∑ β : Fin 4,
                |(sl2c_to_lorentz g.2).val α 2 * (sl2c_to_lorentz g.2).val β 2 +
                  (sl2c_to_lorentz g.2).val α 3 * (sl2c_to_lorentz g.2).val β 3| *
                (C / (1 + ‖y‖) ^ 3) :=
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
                mul_le_mul_of_nonneg_left (hC s ⟨hs.1.le, hs.2.le⟩ y α β).2.2 (abs_nonneg _)
          _ = B y := by simp only [B, M, ← Finset.sum_mul]; ring
  exact ⟨hconv, hharm, hRiem, hEin⟩

theorem localizedVacuumGW_convergentArea_araki_balance
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
      LinearizedEinsteinExistence.localizedVacuumGW ∧
    (∀ (x : MinkowskiSpace) (μ : Fin 4),
      lorenzDiv LinearizedEinsteinExistence.localizedVacuumGW μ x = 0) ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) 0) < ⊤ ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g))
        (LinearizedAreaIdentity.areaAccel
          LinearizedEinsteinExistence.localizedVacuumGW g s) s ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
          LinearizedEinsteinExistence.localizedVacuumGW g)) s / (4 * G) = 0) := by
  obtain ⟨hconv, hharm, hRiem, hEin0⟩ := localizedVacuumGW_convergentArea
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b := fun x a b => by
    rw [hEin0 x a b, classicalWaveStressEnergy_zero_eq m hm x]
    simp
  have hbal :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_convergent_area_iff_linearized_einstein
      hm hG hconv 0).mpr hEin
  exact ⟨hconv, hharm, hRiem, hEin, hbal⟩

end MainTheorems

section WitnessesAndControls

theorem exists_nonzero_wave_convergentArea_einstein_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * G))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
          (LinearizedAreaIdentity.areaAccel h g s) s ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * G) = 0) ∧
      (¬ ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0) ∧
      (∃ g : PoincareCover,
        (∀ s : ℝ,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
        ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B) := by
  obtain ⟨f, _, hf_ne, hwave, hT00, _, _, _, _, _⟩ :=
    LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution m hm G hG
  rw [classicalWave_existence_eq] at hwave
  rw [classicalWaveStressEnergy_existence_eq] at hT00
  let h := convergentAreaSolution m hm G f
  have hEin := (convergentAreaSolution_linearized_einstein m hm G f).2
  obtain ⟨hconv, hbal⟩ := convergentAreaSolution_araki_area_balance hm hG f
  have hnot_harm := (convergentAreaSolution_not_harmonic_of_nonzero_energy hm hG f hT00).2
  have hunbdd := convergentArea_nonzero_energy_area_unbounded_below hm hG f hT00 hconv hEin
  have hG00 : ∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x := by
    obtain ⟨x, hx⟩ := hT00
    refine ⟨x, ?_⟩
    rw [hEin x 0 0]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hh_ne : ∃ x : MinkowskiSpace, h x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfun : h = 0 := funext hall
    obtain ⟨x, hx⟩ := hG00
    have hzero : linEinstein (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) 0 0 x = 0 := by
      have h0 := (EntropyAreaControls.linRiemann_pureGauge_eq_zero
        (ξ := 0) (fun _ => contDiff_const) x).2.2.2.2 0 0
      have hpg0 : LinearizedAreaIdentity.pureGauge (0 : (Fin 4 → ℝ) → Fin 4 → ℝ) = 0 := by
        ext z a b
        simp [LinearizedAreaIdentity.pureGauge, pd_const]
      rwa [hpg0] at h0
    rw [hfun, hzero] at hx
    exact lt_irrefl 0 hx
  exact ⟨f, h, hf_ne, hwave, hT00, hconv, hG00, hh_ne, hEin, hbal, hnot_harm, hunbdd⟩

theorem nonzero_wave_convergentArea_einstein_unit_witness :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave 1 one_pos f x ≠ 0) ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData 1 one_pos (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * 1))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
          (LinearizedAreaIdentity.areaAccel h g s) s ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
            (4 * 1) = 0) ∧
      (¬ ∀ (x : MinkowskiSpace) (μ : Fin 4), lorenzDiv h μ x = 0) ∧
      (¬ HasCompactSupport (convergentAreaGauge 1 one_pos 1 f)) ∧
      (∃ g : PoincareCover,
        (∀ s : ℝ,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s ≤ 0) ∧
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) 0 < 0 ∧
        ∀ B : ℝ, ∃ s : ℝ, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s < B) := by
  obtain ⟨f, h, hf_ne, hwave, hT00, hconv, hG00, hh_ne, hEin, hbal, hnot_harm, hunbdd⟩ :=
    exists_nonzero_wave_convergentArea_einstein_witness one_pos one_pos
  have hnot_cs :=
    convergentAreaGauge_not_compactSupport_of_nonzero_energy one_pos one_ne_zero f hT00
  exact ⟨f, h, hf_ne, hwave, hT00, hconv, hG00, hh_ne, hEin, hbal, hnot_harm, hnot_cs, hunbdd⟩

theorem compactGauge_gravitySolution_not_convergentArea_unit_witness :
    ∃ (f : SchwartzSpace4) (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ),
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace,
        0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      ¬ Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
          LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ
            (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
      ¬ CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
          (LinearizedAreaIdentity.gaugeTransform
            (LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 f) ξ) := by
  obtain ⟨f, _, hf_ne, _, hT00, _, _, _, _, _⟩ :=
    LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution 1 one_pos 1 one_pos
  rw [classicalWaveStressEnergy_existence_eq] at hT00
  obtain ⟨ξ, hξ, hsupp, hne, _, _⟩ := LinearizedAreaIdentity.compactGauge_nonzero_witness
  have hres := compactGauge_gravitySolution_not_convergentArea one_pos one_ne_zero f hT00
    (fun a => (hξ a).of_le (by simp)) hsupp
  exact ⟨f, ξ, hf_ne, hT00, hξ, hsupp, hne, hres.1, hres.2⟩

end WitnessesAndControls

assert_pure_kernel modeVelocity4
assert_pure_kernel rawUnitMassGauge
assert_pure_kernel smoothUnitMassGauge
assert_pure_kernel smoothDipoleGauge
assert_pure_kernel monopoleWeight
assert_pure_kernel dipoleWeight
assert_pure_kernel convergentAreaGauge
assert_pure_kernel convergentAreaSolution

assert_no_sorry convergentAreaGauge_smooth
assert_no_sorry convergentAreaSolution_linearized_einstein
assert_no_sorry convergentAreaSolution_not_harmonic_of_nonzero_energy
assert_no_sorry compactGauge_gravitySolution_not_convergentArea
assert_no_sorry convergentArea_nonzero_energy_area_unbounded_below
assert_no_sorry localizedVacuumGW_convergentArea
assert_no_sorry localizedVacuumGW_convergentArea_araki_balance
assert_no_sorry compactGauge_gravitySolution_not_convergentArea_unit_witness

assert_pure_kernel convergentAreaGauge_smooth
assert_pure_kernel convergentAreaSolution_linearized_einstein
assert_pure_kernel convergentAreaSolution_not_harmonic_of_nonzero_energy
assert_pure_kernel compactGauge_gravitySolution_not_convergentArea
assert_pure_kernel convergentArea_nonzero_energy_area_unbounded_below
assert_pure_kernel localizedVacuumGW_convergentArea
assert_pure_kernel localizedVacuumGW_convergentArea_araki_balance
assert_pure_kernel compactGauge_gravitySolution_not_convergentArea_unit_witness

end PhysProof.ConvergentAreaObstruction
