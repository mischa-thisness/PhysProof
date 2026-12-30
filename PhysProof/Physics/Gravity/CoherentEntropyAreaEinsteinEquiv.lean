import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Coherent Entropy-Area Einstein Equivalence — S'' + areaAccel/(4G) = 0 on all null-shifted wedges iff linEinstein h = 8πG·T(φ_f); assumes 1/(4G), flat 4D background, linearized admissible h, free massive scalar coherent states. -/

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
open PhysProof.Physics.QFT.FreeField
open scoped BigOperators ContDiff

namespace PhysProof.CoherentEntropyAreaEinsteinEquiv

section Definitions

def poincareFirstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  LinearizedAreaIdentity.firstOrderArea (LinearizedAreaIdentity.pullbackPerturbation g h) 0 s

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ConvergentAreaPerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  admissible : LinearizedAreaIdentity.AdmissiblePerturbation h
  plane_area_integrable : ∀ (g : PoincareCover) (s : ℝ),
    Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.stdEdgeParam s y) 3 3)
  plane_area_deriv_dominated : ∀ (g : PoincareCover) (s₀ : ℝ),
    ∃ (δ : ℝ) (B₁ B₂ : (Fin 2 → ℝ) → ℝ),
      0 < δ ∧ Integrable B₁ ∧ Integrable B₂ ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
        |deriv (fun τ =>
          LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) s| ≤ B₁ y) ∧
      (∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
        |deriv (deriv (fun τ =>
          LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g h
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s| ≤ B₂ y)

def wedgeArakiEntropy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  let ts : PoincareCover := (![s, s, 0, 0], 1)
  (arakiRelativeEntropy
    (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f)).toReal

end Definitions

section PrivateBridges

private theorem classicalWave_existence_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    LinearizedEinsteinExistence.classicalWave m hm f =
      ClassicalWaveModularEnergy.classicalWave m hm f := rfl

private theorem classicalWaveStressEnergy_existence_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    LinearizedEinsteinExistence.classicalWaveStressEnergy m hm f =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f := rfl

private theorem classicalWaveStressEnergy_cut_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    CutWedgeRelativeEntropy.classicalWaveStressEnergy m hm f =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f := rfl

private theorem poincareEdgeParam_planes_eq :
    PlanesToLinearizedEinstein.poincareEdgeParam = LinearizedAreaIdentity.poincareEdgeParam := rfl

private theorem poincareNullDir_planes_eq :
    PlanesToLinearizedEinstein.poincareNullDir = LinearizedAreaIdentity.poincareNullDir := rfl

private theorem linRicciMatrix_planes_eq :
    PlanesToLinearizedEinstein.linRicciMatrix = LinearizedAreaIdentity.linRicciMatrix := rfl

private theorem admissible_of_existence
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedEinsteinExistence.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation h :=
  ⟨hh.smooth, hh.symm, hh.plane_deriv_decay, hh.ricci_null_hyperplane_integrable⟩

private theorem smooth_pullbackPerturbation_aux (g : PoincareCover)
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

private theorem edgePoint_zero_eq_stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) :
    LinearizedAreaIdentity.edgePoint 0 s y = LinearizedAreaIdentity.stdEdgeParam s y := by
  ext i
  fin_cases i <;> simp [LinearizedAreaIdentity.edgePoint, LinearizedAreaIdentity.stdEdgeParam]

private theorem hasDerivAt_stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) :
    HasDerivAt (fun τ : ℝ => LinearizedAreaIdentity.stdEdgeParam τ y)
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

private theorem deriv_comp_stdEdgeParam {F : (Fin 4 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (s : ℝ) (y : Fin 2 → ℝ) :
    deriv (fun τ : ℝ => F (LinearizedAreaIdentity.stdEdgeParam τ y)) s =
      LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 s y) := by
  have hcomp :=
    (hF.differentiable (by simp)
      (LinearizedAreaIdentity.stdEdgeParam s y)).hasFDerivAt.comp_hasDerivAt
      s (hasDerivAt_stdEdgeParam s y)
  have hvec : LinearizedAreaIdentity.stdNullVec =
      (Pi.single (0 : Fin 4) (1 : ℝ)) + (Pi.single (1 : Fin 4) (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
  rw [hvec, map_add] at hcomp
  change deriv (F ∘ fun τ : ℝ => LinearizedAreaIdentity.stdEdgeParam τ y) s = _
  rw [hcomp.deriv, edgePoint_zero_eq_stdEdgeParam]
  rfl

private theorem second_deriv_comp_stdEdgeParam {F : (Fin 4 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (s : ℝ) (y : Fin 2 → ℝ) :
    deriv (deriv (fun τ : ℝ => F (LinearizedAreaIdentity.stdEdgeParam τ y))) s =
      LinearizedAreaIdentity.nullDeriv (LinearizedAreaIdentity.nullDeriv F)
        (LinearizedAreaIdentity.edgePoint 0 s y) := by
  have hnd : ContDiff ℝ ∞ (LinearizedAreaIdentity.nullDeriv F) :=
    (contDiffOn_univ.1 (smooth_pd isOpen_univ hF.contDiffOn 0)).add
      (contDiffOn_univ.1 (smooth_pd isOpen_univ hF.contDiffOn 1))
  have h1 : deriv (fun τ : ℝ => F (LinearizedAreaIdentity.stdEdgeParam τ y)) =
      fun τ => LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.stdEdgeParam τ y) := by
    funext τ
    rw [deriv_comp_stdEdgeParam hF τ y, edgePoint_zero_eq_stdEdgeParam]
  rw [h1]
  exact deriv_comp_stdEdgeParam hnd s y

private theorem classicalWave_isKleinGordon (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    NullRayEntropyDerivative.IsKleinGordonSolution (2 * Real.pi * m)
      (ClassicalWaveModularEnergy.classicalWave m hm f) := by
  refine ⟨ClassicalWaveModularEnergy.contDiff_classicalWave m hm f, fun x => ?_⟩
  have hkg := ClassicalWaveModularEnergy.classicalWave_kleinGordon m hm f x
  rw [Fin.sum_univ_three] at hkg
  have hs0 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := rfl
  have hs1 : (Fin.succ (1 : Fin 3) : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [hs0, hs1, hs2] at hkg
  unfold flatDalembertian
  simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
  norm_num
  linarith

private theorem classicalWave_hasLocallyUniformSliceDecay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    NullRayEntropyDerivative.HasLocallyUniformSliceDecay
      (ClassicalWaveModularEnergy.classicalWave m hm f) := by
  refine ⟨ClassicalWaveModularEnergy.contDiff_classicalWave m hm f, fun R hR => ?_⟩
  obtain ⟨C₀, hC₀, hb₀⟩ :=
    ClassicalWaveModularEnergy.classicalWave_locallyUniform_spatialDecay m hm f R 3
  have h1ex : ∀ a : Fin 4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
        (1 + ‖x‖) ^ 3 *
          |ClassicalWaveModularEnergy.classicalWave m hm (PauliJordan.coordinateDeriv a f)
            (ClassicalWaveModularEnergy.spacetimePoint t x)| ≤ C := fun a =>
    ClassicalWaveModularEnergy.classicalWave_locallyUniform_spatialDecay m hm
      (PauliJordan.coordinateDeriv a f) R 3
  have h2ex : ∀ a b : Fin 4, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
        (1 + ‖x‖) ^ 3 *
          |ClassicalWaveModularEnergy.classicalWave m hm
            (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv b f))
            (ClassicalWaveModularEnergy.spacetimePoint t x)| ≤ C := fun a b =>
    ClassicalWaveModularEnergy.classicalWave_locallyUniform_spatialDecay m hm
      (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv b f)) R 3
  choose C₁ hC₁ hb₁ using h1ex
  choose C₂ hC₂ hb₂ using h2ex
  let C : ℝ :=
    C₀ + (∑ a : Fin 4, C₁ a) + ∑ a : Fin 4, ∑ b : Fin 4, C₂ a b
  have hC1_nn : 0 ≤ ∑ a : Fin 4, C₁ a := Finset.sum_nonneg fun a _ => hC₁ a
  have hC2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, C₂ a b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC₂ a b
  have hC_nn : 0 ≤ C := by linarith
  refine ⟨C, hC_nn, fun t ht x => ?_⟩
  let xm : PauliJordan.Momentum := WithLp.toLp 2 x
  have hnorm_le : ‖x‖ ≤ ‖xm‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg xm)]
    intro i
    simpa only [xm, Real.norm_eq_abs] using PiLp.norm_apply_le xm i
  have hpow_le : (1 + ‖x‖) ^ 3 ≤ (1 + ‖xm‖) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hpt : NullRayEntropyDerivative.slicePoint t x =
      ClassicalWaveModularEnergy.spacetimePoint t xm := rfl
  rw [hpt]
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · have hstep := mul_le_mul_of_nonneg_right hpow_le
      (abs_nonneg (ClassicalWaveModularEnergy.classicalWave m hm f
        (ClassicalWaveModularEnergy.spacetimePoint t xm)))
    exact hstep.trans ((hb₀ t ht xm).trans (by linarith))
  · rw [ClassicalWaveModularEnergy.pd_classicalWave]
    have hstep := mul_le_mul_of_nonneg_right hpow_le
      (abs_nonneg (ClassicalWaveModularEnergy.classicalWave m hm
        (PauliJordan.coordinateDeriv a f) (ClassicalWaveModularEnergy.spacetimePoint t xm)))
    have hleC₁ : C₁ a ≤ ∑ a' : Fin 4, C₁ a' :=
      Finset.single_le_sum (fun a' _ => hC₁ a') (Finset.mem_univ a)
    exact hstep.trans ((hb₁ a t ht xm).trans (by linarith))
  · have hpd2 : pd a (pd b (ClassicalWaveModularEnergy.classicalWave m hm f))
        (ClassicalWaveModularEnergy.spacetimePoint t xm) =
        ClassicalWaveModularEnergy.classicalWave m hm
          (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv b f))
          (ClassicalWaveModularEnergy.spacetimePoint t xm) := by
      have h1 : pd b (ClassicalWaveModularEnergy.classicalWave m hm f) =
          ClassicalWaveModularEnergy.classicalWave m hm (PauliJordan.coordinateDeriv b f) :=
        funext (ClassicalWaveModularEnergy.pd_classicalWave m hm b f)
      rw [h1, ClassicalWaveModularEnergy.pd_classicalWave]
    rw [hpd2]
    have hstep := mul_le_mul_of_nonneg_right hpow_le
      (abs_nonneg (ClassicalWaveModularEnergy.classicalWave m hm
        (PauliJordan.coordinateDeriv a (PauliJordan.coordinateDeriv b f))
        (ClassicalWaveModularEnergy.spacetimePoint t xm)))
    have hle1 : C₂ a b ≤ ∑ b' : Fin 4, C₂ a b' :=
      Finset.single_le_sum (fun b' _ => hC₂ a b') (Finset.mem_univ b)
    have hle2 : (∑ b' : Fin 4, C₂ a b') ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, C₂ a' b' :=
      Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hC₂ a' b')
        (Finset.mem_univ a)
    exact hstep.trans ((hb₂ a b t ht xm).trans (by linarith))

private theorem classicalWave_pullback_eq (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    NullRayEntropyDerivative.pullbackScalar (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWave m hm f) =
      ClassicalWaveModularEnergy.classicalWave m hm (poincareActTestFn g⁻¹ f) := by
  funext x
  exact (ClassicalWaveModularEnergy.classicalWave_poincareActTestFn_inv m hm g f x).symm

private theorem classicalWaveStressEnergy_null_hyperplane_integrable
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (PlanesToLinearizedEinstein.poincareEdgeParam g z.1 z.2))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) := by
  let h₀ := LinearizedEinsteinExistence.gravitySolution m hm 1 f
  have hadm := LinearizedEinsteinExistence.gravitySolution_admissible m hm 1 f
  have heq_e := LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm 1 f
  have hnull : lorentzInner (PlanesToLinearizedEinstein.poincareNullDir g)
      (PlanesToLinearizedEinstein.poincareNullDir g) = 0 :=
    (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1
  have hquad_η : quad (minkowskiMat (d := 4))
      (PlanesToLinearizedEinstein.poincareNullDir g)
      (PlanesToLinearizedEinstein.poincareNullDir g) = 0 := by
    rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
    exact hnull
  have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (PlanesToLinearizedEinstein.poincareEdgeParam g z.1 z.2))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) =
      fun z => (1 / (8 * Real.pi)) *
        quad (LinearizedEinsteinExistence.linRicciMatrix h₀
            (LinearizedEinsteinExistence.poincareEdgeParam g z.1 z.2))
          (LinearizedEinsteinExistence.poincareNullDir g)
          (LinearizedEinsteinExistence.poincareNullDir g) := by
    funext z
    let x := PlanesToLinearizedEinstein.poincareEdgeParam g z.1 z.2
    let k := PlanesToLinearizedEinstein.poincareNullDir g
    have hmat : LinearizedEinsteinExistence.linEinsteinMatrix h₀ x =
        LinearizedEinsteinExistence.linRicciMatrix h₀ x -
          (linScalarCurvature h₀ x / 2) • minkowskiMat (d := 4) := by
      ext a b
      simp [LinearizedEinsteinExistence.linEinsteinMatrix,
        LinearizedEinsteinExistence.linRicciMatrix, linEinstein]
    have hmat2 : LinearizedEinsteinExistence.linEinsteinMatrix h₀ x =
        (8 * Real.pi) • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x := by
      ext a b
      have h1 := heq_e x a b
      rw [classicalWaveStressEnergy_existence_eq] at h1
      simpa only [LinearizedEinsteinExistence.linEinsteinMatrix, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, mul_one] using h1
    have hq_eq : quad (LinearizedEinsteinExistence.linRicciMatrix h₀ x) k k =
        8 * Real.pi *
          quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k := by
      have hq1 : quad (LinearizedEinsteinExistence.linEinsteinMatrix h₀ x) k k =
          quad (LinearizedEinsteinExistence.linRicciMatrix h₀ x) k k := by
        rw [hmat]
        simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        rw [← quad, ← quad, hquad_η, mul_zero, sub_zero]
      have hq2 : quad (LinearizedEinsteinExistence.linEinsteinMatrix h₀ x) k k =
          8 * Real.pi *
            quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k := by
        rw [hmat2]
        simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    change quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k =
      (1 / (8 * Real.pi)) * quad (LinearizedEinsteinExistence.linRicciMatrix h₀ x) k k
    rw [hq_eq]
    field_simp [Real.pi_ne_zero]
  rw [hfun]
  exact (hadm.ricci_null_hyperplane_integrable g).const_mul (1 / (8 * Real.pi))

private theorem integrable_inv_one_add_norm_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private theorem linRicci_plane_integrable_of_admissible
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (g : PoincareCover) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (PlanesToLinearizedEinstein.linRicciMatrix h
          (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) := by
  obtain ⟨C, hC⟩ := hh.plane_deriv_decay g 0
  let C₁ : ℝ := max C 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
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
          have htri : |pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x -
              pd d (pd b (fun z => h z a a)) x + pd d (pd a (fun z => h z a b)) x| ≤
              |pd a (pd b (fun z => h z d a)) x| + |pd a (pd a (fun z => h z d b)) x| +
              |pd d (pd b (fun z => h z a a)) x| + |pd d (pd a (fun z => h z a b)) x| := by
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
            linarith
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

private theorem classicalWaveStressEnergy_plane_integrable
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) := by
  let f' := poincareActTestFn g⁻¹ f
  have hT_dec := NullRayEntropyDerivative.canonicalScalarStressEnergy_sliceDecay
    (M := 2 * Real.pi * m) (classicalWave_hasLocallyUniformSliceDecay m hm f')
  obtain ⟨C, hC_nn, hC⟩ := hT_dec.2 0 le_rfl
  have hfun : (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (PlanesToLinearizedEinstein.poincareEdgeParam g 0 y))
        (PlanesToLinearizedEinstein.poincareNullDir g)
        (PlanesToLinearizedEinstein.poincareNullDir g)) =
      fun y =>
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
            (LinearizedAreaIdentity.stdEdgeParam 0 y))
          LinearizedAreaIdentity.stdNullVec LinearizedAreaIdentity.stdNullVec := by
    funext y
    have hcov := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv
      m hm g f (LinearizedAreaIdentity.stdEdgeParam 0 y)
    rw [hcov]
    exact (quad_congr (sl2c_to_lorentz g.2).val _ _ _).symm
  rw [hfun]
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y))
        LinearizedAreaIdentity.stdNullVec LinearizedAreaIdentity.stdNullVec) := by
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam 0 y) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
    have hT_c : ∀ a b : Fin 4, Continuous (fun x =>
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f' x a b) := fun a b =>
      continuousOn_univ.mp
        ((ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f') a b).continuousOn
    have hexp : (fun y : Fin 2 → ℝ =>
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
            (LinearizedAreaIdentity.stdEdgeParam 0 y))
          LinearizedAreaIdentity.stdNullVec LinearizedAreaIdentity.stdNullVec) =
        fun y =>
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0 +
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1 +
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0 +
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
              (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 1 := by
      funext y
      simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
        LinearizedAreaIdentity.stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hexp]
    exact ((((hT_c 0 0).comp hstd).add ((hT_c 0 1).comp hstd)).add
      ((hT_c 1 0).comp hstd)).add ((hT_c 1 1).comp hstd)
  refine (integrable_inv_one_add_norm_cube_fin2.const_mul (4 * C)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  let x3 : Fin 3 → ℝ := ![0, y 0, y 1]
  have hpt : LinearizedAreaIdentity.stdEdgeParam 0 y =
      NullRayEntropyDerivative.slicePoint 0 x3 := by
    ext i
    fin_cases i <;>
      simp [LinearizedAreaIdentity.stdEdgeParam, NullRayEntropyDerivative.slicePoint, x3]
  have hnorm_eq : ‖y‖ ≤ ‖x3‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x3)]
    intro i
    fin_cases i
    · simpa [x3, Real.norm_eq_abs] using norm_le_pi_norm x3 1
    · simpa [x3, Real.norm_eq_abs] using norm_le_pi_norm x3 2
  have hpow3 : (1 + ‖y‖) ^ 3 ≤ (1 + ‖x3‖) ^ 5 := by
    have h1 : 1 ≤ 1 + ‖x3‖ := by linarith [norm_nonneg x3]
    have h3 : (1 + ‖y‖) ^ 3 ≤ (1 + ‖x3‖) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    exact h3.trans (pow_le_pow_right₀ h1 (by decide : 3 ≤ 5))
  have hentry (a b : Fin 4) :
      |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) a b| ≤ C / (1 + ‖y‖) ^ 3 := by
    rw [hpt, le_div_iff₀ (by positivity)]
    have hb := (hC 0 (by simp) x3 a b 0).1
    have hstep : |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (NullRayEntropyDerivative.slicePoint 0 x3) a b| * (1 + ‖y‖) ^ 3 ≤
        (1 + ‖x3‖) ^ 5 * |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (NullRayEntropyDerivative.slicePoint 0 x3) a b| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hpow3 (abs_nonneg _)
    exact hstep.trans hb
  rw [Real.norm_eq_abs]
  have hexp : quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y))
      LinearizedAreaIdentity.stdNullVec LinearizedAreaIdentity.stdNullVec =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 1 := by
    simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      LinearizedAreaIdentity.stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hexp]
  have htri : |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0 +
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 1| ≤
      |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0| +
      |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1| +
      |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0| +
      |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
        (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 1| := by
    have t1 := abs_add_le
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0 +
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1 +
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0)
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 1)
    have t2 := abs_add_le
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0 +
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1)
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 1 0)
    have t3 := abs_add_le
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 0)
      (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 0 1)
    linarith
  have hsum := add_le_add (add_le_add (add_le_add (hentry 0 0) (hentry 0 1)) (hentry 1 0))
    (hentry 1 1)
  linarith [show 4 * C * (1 / (1 + ‖y‖) ^ 3) = C / (1 + ‖y‖) ^ 3 + C / (1 + ‖y‖) ^ 3 +
    C / (1 + ‖y‖) ^ 3 + C / (1 + ‖y‖) ^ 3 by ring]

private theorem exists_joint_decay_seq
    {m : ℝ} (hm : 0 < m)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f : SchwartzSpace4) :
    ∃ seq : ℕ → MinkowskiSpace,
      Tendsto (fun n => linEinstein h 0 0 (seq n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f (seq n) 0 0)
        atTop (𝓝 0) := by
  refine ⟨fun n => PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0], ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hh.plane_deriv_decay 1 0
    have hpoinc1 : ∀ y : Fin 2 → ℝ,
        LinearizedAreaIdentity.poincareEdgeParam 1 0 y =
          PlanesToLinearizedEinstein.stdEdgeParam 0 y := fun y => by
      change lorentzAction (sl2c_to_lorentz 1) (LinearizedAreaIdentity.stdEdgeParam 0 y) + 0 =
        PlanesToLinearizedEinstein.stdEdgeParam 0 y
      simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val,
        LinearizedAreaIdentity.stdEdgeParam, PlanesToLinearizedEinstein.stdEdgeParam]
    exact PlanesToLinearizedEinstein.tendsto_linEinstein_of_second_deriv_decay hh.smooth
      (C := C) fun y a b c d => by simpa only [hpoinc1 y] using (hC y a b c d).2
  · have hT_dec := NullRayEntropyDerivative.canonicalScalarStressEnergy_sliceDecay
      (M := 2 * Real.pi * m) (classicalWave_hasLocallyUniformSliceDecay m hm f)
    obtain ⟨C, hC_nn, hC⟩ := hT_dec.2 0 le_rfl
    have hlim : Tendsto (fun n : ℕ => C / (1 + (n : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (1 + (n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul C
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [Real.norm_eq_abs]
    let x3 : Fin 3 → ℝ := ![0, (n : ℝ), 0]
    have hpt : PlanesToLinearizedEinstein.stdEdgeParam 0 ![(n : ℝ), 0] =
        NullRayEntropyDerivative.slicePoint 0 x3 := by
      ext i
      fin_cases i <;> simp [PlanesToLinearizedEinstein.stdEdgeParam,
        NullRayEntropyDerivative.slicePoint, x3]
    have hn_le : (n : ℝ) ≤ ‖x3‖ := by
      have h1 := norm_le_pi_norm x3 1
      simpa [x3, Real.norm_eq_abs] using h1
    have h1n : (1 + (n : ℝ)) ≤ (1 + ‖x3‖) ^ 5 := by
      have h1 : 1 ≤ 1 + ‖x3‖ := by linarith [norm_nonneg x3]
      calc (1 + (n : ℝ)) ≤ 1 + ‖x3‖ := by linarith
        _ = (1 + ‖x3‖) ^ 1 := (pow_one _).symm
        _ ≤ (1 + ‖x3‖) ^ 5 := pow_le_pow_right₀ h1 (by decide : 1 ≤ 5)
    dsimp only
    rw [hpt, le_div_iff₀ (by positivity)]
    have hb := (hC 0 (by simp) x3 0 0 0).1
    have hstep : |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (NullRayEntropyDerivative.slicePoint 0 x3) 0 0| * (1 + (n : ℝ)) ≤
        (1 + ‖x3‖) ^ 5 * |ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (NullRayEntropyDerivative.slicePoint 0 x3) 0 0| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1n (abs_nonneg _)
    exact hstep.trans hb

private theorem classicalWave_zero_eq_zero (m : ℝ) (hm : 0 < m) (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWave m hm 0 x = 0 := by
  unfold ClassicalWaveModularEnergy.classicalWave ClassicalWaveModularEnergy.classicalWaveFourier
  rw [massShellRestrictionFn_zero]
  simp

private theorem classicalWaveStressEnergy_zero_eq_zero (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) :
    ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x = 0 := by
  have hφ : ClassicalWaveModularEnergy.classicalWave m hm 0 = fun _ => 0 :=
    funext (classicalWave_zero_eq_zero m hm)
  ext a b
  unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy scalarKinetic
    ClassicalWaveModularEnergy.classicalMassPotential
  rw [hφ]
  simp [pd_const]

private theorem pd_eq_zero_of_notMem_closed {K : Set (Fin 4 → ℝ)} (hK : IsClosed K)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ∀ x, x ∉ K → φ x = 0)
    (c : Fin 4) {x : Fin 4 → ℝ} (hx : x ∉ K) :
    pd c φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun z hz => hφ z hz
  rw [pd, hev.fderiv_eq, fderiv_const_apply]
  simp

private theorem pureGauge_rad_outside {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hsupp : HasCompactSupport ξ) (g : PoincareCover) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (s : ℝ) (y : Fin 2 → ℝ), R < ‖y‖ →
        LinearizedAreaIdentity.poincareEdgeParam g s y ∉ tsupport ξ := by
  obtain ⟨R₀, hR₀_sub⟩ := hsupp.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  have hR₀_bound : ∀ x ∈ tsupport ξ, ‖x‖ ≤ max R₀ 0 := fun x hx => by
    have hmem : x ∈ Metric.closedBall (0 : Fin 4 → ℝ) R₀ := hR₀_sub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R₀ 0)
  let R : ℝ := 2 * (max R₀ 0 + ‖g.1‖)
  have hR_nn : 0 ≤ R := by
    dsimp only [R]
    linarith [le_max_right R₀ 0, norm_nonneg g.1]
  refine ⟨R, hR_nn, fun s y hy hmem => ?_⟩
  let Λ : RestrictedLorentzGroup := sl2c_to_lorentz g.2
  let u : Fin 4 → ℝ := Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y
  have hu_eq : u = LinearizedAreaIdentity.poincareEdgeParam g s y - g.1 := by
    simp only [u, Λ, LinearizedAreaIdentity.poincareEdgeParam, lorentzAction, add_sub_cancel_right]
  have hquad_eq : quad minkowskiMetric u u =
      quad minkowskiMetric (LinearizedAreaIdentity.stdEdgeParam s y)
        (LinearizedAreaIdentity.stdEdgeParam s y) := by
    change quad minkowskiMetric (Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y)
        (Λ.val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y) = _
    rw [← quad_congr Λ.val, Λ.property.1]
  have hquad_expand : ∀ v : Fin 4 → ℝ,
      quad minkowskiMetric v v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := fun v => by
    simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMetric,
      Matrix.diagonal_apply]
    norm_num
    ring
  rw [hquad_expand, hquad_expand] at hquad_eq
  have hstd_rhs : -(LinearizedAreaIdentity.stdEdgeParam s y 0 ^ 2) +
      LinearizedAreaIdentity.stdEdgeParam s y 1 ^ 2 +
      LinearizedAreaIdentity.stdEdgeParam s y 2 ^ 2 +
      LinearizedAreaIdentity.stdEdgeParam s y 3 ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    simp only [LinearizedAreaIdentity.stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hstd_rhs] at hquad_eq
  have hp_bd : ‖LinearizedAreaIdentity.poincareEdgeParam g s y‖ ≤ max R₀ 0 :=
    hR₀_bound (LinearizedAreaIdentity.poincareEdgeParam g s y) hmem
  have hsub_le : ‖LinearizedAreaIdentity.poincareEdgeParam g s y - g.1‖ ≤
      ‖LinearizedAreaIdentity.poincareEdgeParam g s y‖ + ‖g.1‖ :=
    norm_sub_le (LinearizedAreaIdentity.poincareEdgeParam g s y) g.1
  have hu_norm : ‖u‖ ≤ max R₀ 0 + ‖g.1‖ := by
    rw [hu_eq]
    linarith
  have hu_comp (i : Fin 4) : u i ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
    nlinarith [sq_abs (u i), norm_nonneg u, abs_nonneg (u i)]
  have hy_sq : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
    have h0 : |y 0| ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (y 1)]
    have h1 : |y 1| ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (y 0)]
    have hle : ‖y‖ ≤ max |y 0| |y 1| := by
      rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
      intro i
      fin_cases i <;> simp [Real.norm_eq_abs]
    have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 := by nlinarith [norm_nonneg y]
    rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hsq <;> linarith
  have hsq_le : ‖y‖ ^ 2 ≤ R ^ 2 := by
    dsimp only [R]
    nlinarith [hu_comp 1, hu_comp 2, hu_comp 3, sq_nonneg (u 0), norm_nonneg u, hu_norm,
      le_max_right R₀ 0, norm_nonneg g.1]
  nlinarith [norm_nonneg y, hR_nn]

private theorem pureGauge_vanish_outside {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ} :
    (∀ (a b : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      LinearizedAreaIdentity.pureGauge ξ x a b = 0) ∧
    (∀ (a b c : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      pd c (fun z => LinearizedAreaIdentity.pureGauge ξ z a b) x = 0) ∧
    (∀ (a b c d : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      pd c (pd d (fun z => LinearizedAreaIdentity.pureGauge ξ z a b)) x = 0) := by
  have hK : IsClosed (tsupport ξ) := isClosed_tsupport ξ
  have hξ_out : ∀ (a : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ → ξ x a = 0 := fun a x hx =>
    congrFun (image_eq_zero_of_notMem_tsupport hx) a
  have hh_out : ∀ (a b : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      LinearizedAreaIdentity.pureGauge ξ x a b = 0 := fun a b x hx => by
    change pd a (fun z => ξ z b) x + pd b (fun z => ξ z a) x = 0
    rw [pd_eq_zero_of_notMem_closed hK (hξ_out b) a hx,
      pd_eq_zero_of_notMem_closed hK (hξ_out a) b hx, add_zero]
  have hpd1_out : ∀ (a b c : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      pd c (fun z => LinearizedAreaIdentity.pureGauge ξ z a b) x = 0 := fun a b c x hx =>
    pd_eq_zero_of_notMem_closed hK (hh_out a b) c hx
  have hpd2_out : ∀ (a b c d : Fin 4) (x : Fin 4 → ℝ), x ∉ tsupport ξ →
      pd c (pd d (fun z => LinearizedAreaIdentity.pureGauge ξ z a b)) x = 0 := fun a b c d x hx =>
    pd_eq_zero_of_notMem_closed hK (hpd1_out a b d) c hx
  exact ⟨hh_out, hpd1_out, hpd2_out⟩

private theorem pureGauge_admissible
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    LinearizedAreaIdentity.AdmissiblePerturbation (LinearizedAreaIdentity.pureGauge ξ) := by
  let h := LinearizedAreaIdentity.pureGauge ξ
  have hsmooth : Smooth Set.univ h := fun a b => by
    change ContDiffOn ℝ ∞ (fun x => pd a (fun z => ξ z b) x + pd b (fun z => ξ z a) x) Set.univ
    exact (smooth_pd isOpen_univ (hξ b).contDiffOn a).add
      (smooth_pd isOpen_univ (hξ a).contDiffOn b)
  have hsymm : ∀ x, (h x)ᵀ = h x := fun x => by
    ext a b
    simp [h, LinearizedAreaIdentity.pureGauge, add_comm]
  refine ⟨hsmooth, hsymm, ?_, ?_⟩
  · intro g s
    obtain ⟨R, hR_nn, hR⟩ := pureGauge_rad_outside hsupp g
    have haff : Continuous (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
      exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    have hbd1 : ∀ a b c : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R,
        |pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ M :=
      fun a b c => by
        have hc : Continuous (fun y : Fin 2 → ℝ =>
            pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y)) :=
          (continuousOn_univ.mp (smooth_pd isOpen_univ (hsmooth a b) c).continuousOn).comp haff
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
          hc.continuousOn
        exact ⟨max M 0, le_max_right _ _, fun y hy =>
          le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left _ _)⟩
    have hbd2 : ∀ a b c d : Fin 4, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R,
        |pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ M :=
      fun a b c d => by
        have hc : Continuous (fun y : Fin 2 → ℝ =>
            pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y)) :=
          (continuousOn_univ.mp
            (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hsmooth a b) d) c).continuousOn).comp
            haff
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) R).exists_bound_of_continuousOn
          hc.continuousOn
        exact ⟨max M 0, le_max_right _ _, fun y hy =>
          le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left _ _)⟩
    choose M₁ hM₁_nn hM₁ using hbd1
    choose M₂ hM₂_nn hM₂ using hbd2
    let S₁ : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, M₁ a b c
    let S₂ : ℝ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, M₂ a b c d
    have hS₁_nn : 0 ≤ S₁ :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => hM₁_nn a b c
    have hS₂_nn : 0 ≤ S₂ :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => hM₂_nn a b c d
    let M : ℝ := S₁ + S₂
    have hM_nn : 0 ≤ M := add_nonneg hS₁_nn hS₂_nn
    refine ⟨M * (1 + R) ^ 3, fun y a b c d => ?_⟩
    by_cases hy : ‖y‖ ≤ R
    · have hymem : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hM1_le : M₁ a b c ≤ M := by
        have h1 : M₁ a b c ≤ ∑ c' : Fin 4, M₁ a b c' :=
          Finset.single_le_sum (fun c' _ => hM₁_nn a b c') (Finset.mem_univ c)
        have h2 : (∑ c' : Fin 4, M₁ a b c') ≤ ∑ b' : Fin 4, ∑ c' : Fin 4, M₁ a b' c' :=
          Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun c' _ => hM₁_nn a b' c')
            (Finset.mem_univ b)
        have h3 : (∑ b' : Fin 4, ∑ c' : Fin 4, M₁ a b' c') ≤ S₁ :=
          Finset.single_le_sum
            (fun a' _ => Finset.sum_nonneg fun b' _ =>
              Finset.sum_nonneg fun c' _ => hM₁_nn a' b' c')
            (Finset.mem_univ a)
        exact ((h1.trans h2).trans h3).trans (le_add_of_nonneg_right hS₂_nn)
      have hM2_le : M₂ a b c d ≤ M := by
        have h1 : M₂ a b c d ≤ ∑ d' : Fin 4, M₂ a b c d' :=
          Finset.single_le_sum (fun d' _ => hM₂_nn a b c d') (Finset.mem_univ d)
        have h2 : (∑ d' : Fin 4, M₂ a b c d') ≤ ∑ c' : Fin 4, ∑ d' : Fin 4, M₂ a b c' d' :=
          Finset.single_le_sum (fun c' _ => Finset.sum_nonneg fun d' _ => hM₂_nn a b c' d')
            (Finset.mem_univ c)
        have h3 : (∑ c' : Fin 4, ∑ d' : Fin 4, M₂ a b c' d') ≤
            ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, M₂ a b' c' d' :=
          Finset.single_le_sum
            (fun b' _ => Finset.sum_nonneg fun c' _ =>
              Finset.sum_nonneg fun d' _ => hM₂_nn a b' c' d')
            (Finset.mem_univ b)
        have h4 : (∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, M₂ a b' c' d') ≤ S₂ :=
          Finset.single_le_sum
            (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun c' _ =>
              Finset.sum_nonneg fun d' _ => hM₂_nn a' b' c' d')
            (Finset.mem_univ a)
        exact (((h1.trans h2).trans h3).trans h4).trans (le_add_of_nonneg_left hS₁_nn)
      have h1R : 1 ≤ 1 + R := by linarith
      have hpow2 : (1 + ‖y‖) ^ 2 ≤ (1 + R) ^ 3 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans
          (pow_le_pow_right₀ h1R (by decide : 2 ≤ 3))
      have hpow3 : (1 + ‖y‖) ^ 3 ≤ (1 + R) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      constructor
      · rw [le_div_iff₀ (by positivity)]
        calc |pd c (fun z => h z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y)| *
              (1 + ‖y‖) ^ 2
            ≤ M * (1 + ‖y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hM₁ a b c y hymem).trans hM1_le) (by positivity)
          _ ≤ M * (1 + R) ^ 3 := mul_le_mul_of_nonneg_left hpow2 hM_nn
      · rw [le_div_iff₀ (by positivity)]
        calc |pd c (pd d (fun z => h z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y)| *
              (1 + ‖y‖) ^ 3
            ≤ M * (1 + ‖y‖) ^ 3 :=
              mul_le_mul_of_nonneg_right ((hM₂ a b c d y hymem).trans hM2_le) (by positivity)
          _ ≤ M * (1 + R) ^ 3 := mul_le_mul_of_nonneg_left hpow3 hM_nn
    · push Not at hy
      have hnotK := hR s y hy
      rw [pureGauge_vanish_outside.2.1 a b c _ hnotK,
        pureGauge_vanish_outside.2.2 a b c d _ hnotK, abs_zero]
      exact ⟨by positivity, by positivity⟩
  · intro g
    have hzero : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) = 0 := by
        ext b d
        exact LinearizedAreaIdentity.linRicci_pureGauge_eq_zero hξ b d _
      rw [hmat]
      simp [quad]
    rw [hzero]
    exact integrable_zero _ _ _

private theorem convergentAreaPerturbation_pureGauge
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    ConvergentAreaPerturbation (LinearizedAreaIdentity.pureGauge ξ) := by
  let h := LinearizedAreaIdentity.pureGauge ξ
  have hadm := pureGauge_admissible hξ hsupp
  refine ⟨hadm, ?_, ?_⟩
  · intro g s
    obtain ⟨R, hR_nn, hR⟩ := pureGauge_rad_outside hsupp g
    have hpb_smooth := smooth_pullbackPerturbation_aux g hadm.smooth
    have hF_smooth : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h z 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h z 3 3) :=
      (contDiffOn_univ.1 (hpb_smooth 2 2)).add (contDiffOn_univ.1 (hpb_smooth 3 3))
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 3 3) :=
      hF_smooth.continuous.comp hstd
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 3 3) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) R) ?_
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right] at hnot
      push Not at hnot
      have hnotK := hR s y hnot
      have hmat : h (LinearizedAreaIdentity.poincareEdgeParam g s y) = 0 := by
        ext a b
        exact pureGauge_vanish_outside.1 a b _ hnotK
      have hpb0 : LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.stdEdgeParam s y) = 0 := by
        unfold LinearizedAreaIdentity.pullbackPerturbation
        change (sl2c_to_lorentz g.2).valᵀ * h (LinearizedAreaIdentity.poincareEdgeParam g s y) *
          (sl2c_to_lorentz g.2).val = 0
        rw [hmat]
        simp
      apply hy
      simp [hpb0]
    exact hcont.integrable_of_hasCompactSupport hcs
  · intro g s₀
    obtain ⟨R, hR_nn, hR⟩ := pureGauge_rad_outside hsupp g
    have hpb_smooth := smooth_pullbackPerturbation_aux g hadm.smooth
    let F : (Fin 4 → ℝ) → ℝ := fun z =>
      LinearizedAreaIdentity.pullbackPerturbation g h z 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g h z 3 3
    have hF_smooth : ContDiff ℝ ∞ F :=
      (contDiffOn_univ.1 (hpb_smooth 2 2)).add (contDiffOn_univ.1 (hpb_smooth 3 3))
    have hnd1_smooth : ContDiff ℝ ∞ (LinearizedAreaIdentity.nullDeriv F) :=
      (contDiffOn_univ.1 (smooth_pd isOpen_univ hF_smooth.contDiffOn 0)).add
        (contDiffOn_univ.1 (smooth_pd isOpen_univ hF_smooth.contDiffOn 1))
    have hnd2_smooth : ContDiff ℝ ∞
        (LinearizedAreaIdentity.nullDeriv (LinearizedAreaIdentity.nullDeriv F)) :=
      (contDiffOn_univ.1 (smooth_pd isOpen_univ hnd1_smooth.contDiffOn 0)).add
        (contDiffOn_univ.1 (smooth_pd isOpen_univ hnd1_smooth.contDiffOn 1))
    have hstd_prod : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
        LinearizedAreaIdentity.stdEdgeParam p.1 p.2) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst
      · exact (continuous_apply 0).comp continuous_snd
      · exact (continuous_apply 1).comp continuous_snd
    let Scomp : Set (ℝ × (Fin 2 → ℝ)) :=
      Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) R
    have hScomp : IsCompact Scomp :=
      isCompact_Icc.prod (isCompact_closedBall (0 : Fin 2 → ℝ) R)
    obtain ⟨M₁, hM₁⟩ := hScomp.exists_bound_of_continuousOn
      (hnd1_smooth.continuous.comp hstd_prod).continuousOn
    obtain ⟨M₂, hM₂⟩ := hScomp.exists_bound_of_continuousOn
      (hnd2_smooth.continuous.comp hstd_prod).continuousOn
    let M : ℝ := max (max M₁ M₂) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let B : (Fin 2 → ℝ) → ℝ := Set.indicator (Metric.closedBall (0 : Fin 2 → ℝ) R) (fun _ => M)
    have hB_int : Integrable B :=
      (integrableOn_const
        (measure_closedBall_lt_top (x := (0 : Fin 2 → ℝ)) (r := R)).ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hF_zero_out : ∀ (y : Fin 2 → ℝ), R < ‖y‖ →
        (fun τ : ℝ => F (LinearizedAreaIdentity.stdEdgeParam τ y)) = fun _ => 0 := fun y hy => by
      funext τ
      have hnotK := hR τ y hy
      have hmat : h (LinearizedAreaIdentity.poincareEdgeParam g τ y) = 0 := by
        ext a b
        exact pureGauge_vanish_outside.1 a b _ hnotK
      have hpb0 : LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.stdEdgeParam τ y) = 0 := by
        unfold LinearizedAreaIdentity.pullbackPerturbation
        change (sl2c_to_lorentz g.2).valᵀ * h (LinearizedAreaIdentity.poincareEdgeParam g τ y) *
          (sl2c_to_lorentz g.2).val = 0
        rw [hmat]
        simp
      simp [F, hpb0]
    refine ⟨1, B, B, one_pos, hB_int, hB_int, ?_, ?_⟩
    · intro s hs y
      by_cases hy : ‖y‖ ≤ R
      · have hymem : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hpmem : (s, y) ∈ Scomp := ⟨Set.Ioo_subset_Icc_self hs, hymem⟩
        change |deriv (fun τ => F (LinearizedAreaIdentity.stdEdgeParam τ y)) s| ≤ B y
        dsimp only [B]
        rw [deriv_comp_stdEdgeParam hF_smooth s y, edgePoint_zero_eq_stdEdgeParam,
          Set.indicator_of_mem hymem]
        exact le_trans (by simpa [Real.norm_eq_abs] using hM₁ (s, y) hpmem)
          ((le_max_left M₁ M₂).trans (le_max_left _ _))
      · push Not at hy
        change |deriv (fun τ => F (LinearizedAreaIdentity.stdEdgeParam τ y)) s| ≤ B y
        rw [hF_zero_out y hy, deriv_const, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => hM_nn) y
    · intro s hs y
      by_cases hy : ‖y‖ ≤ R
      · have hymem : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hpmem : (s, y) ∈ Scomp := ⟨Set.Ioo_subset_Icc_self hs, hymem⟩
        change |deriv (deriv (fun τ => F (LinearizedAreaIdentity.stdEdgeParam τ y))) s| ≤ B y
        dsimp only [B]
        rw [second_deriv_comp_stdEdgeParam hF_smooth s y, edgePoint_zero_eq_stdEdgeParam,
          Set.indicator_of_mem hymem]
        exact le_trans (by simpa [Real.norm_eq_abs] using hM₂ (s, y) hpmem)
          ((le_max_right M₁ M₂).trans (le_max_left _ _))
      · push Not at hy
        change |deriv (deriv (fun τ => F (LinearizedAreaIdentity.stdEdgeParam τ y))) s| ≤ B y
        rw [hF_zero_out y hy, deriv_const', deriv_const, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => hM_nn) y

end PrivateBridges

section EntropyAndAreaBridges

theorem wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    arakiRelativeEntropy
        (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
    wedgeArakiEntropy m hm f g s =
      NullRayEntropyDerivative.poincareWedgeEnergy
        (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f) s := by
  intro ts
  have hcut :=
    CutWedgeRelativeEntropy.poincare_null_shifted_wedge_cut_arakiRelativeEntropy m hm g s f
  refine ⟨hcut.2.2, ?_⟩
  have hcut_eq :
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) =
        ENNReal.ofReal
          (CutWedgeRelativeEntropy.cutWedgeModularEnergy m hm ![s, s, 0, 0]
            (poincareActTestFn g⁻¹ f)) := hcut.2.1
  change (arakiRelativeEntropy
      (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f)).toReal = _
  rw [hcut_eq, ENNReal.toReal_ofReal hcut.1,
    NullRayEntropyDerivative.poincareWedgeEnergy_eq_pullback]
  unfold CutWedgeRelativeEntropy.cutWedgeModularEnergy
    NullRayEntropyDerivative.nullRayWedgeEnergy
  congr 1
  let e : PauliJordan.Momentum ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hpre : e ⁻¹' NullRayEntropyDerivative.wedgeHalfSpace s =
      CutWedgeRelativeEntropy.rightHalfSpace ![s, s, 0, 0] := by
    ext x
    simp [e, NullRayEntropyDerivative.wedgeHalfSpace, CutWedgeRelativeEntropy.rightHalfSpace]
  rw [← hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding _
    (NullRayEntropyDerivative.wedgeHalfSpace s), hpre]
  have hmeas : MeasurableSet (CutWedgeRelativeEntropy.rightHalfSpace ![s, s, 0, 0]) :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
  refine setIntegral_congr_fun hmeas ?_
  intro x _
  dsimp only
  have hs0 : (![s, s, 0, 0] : MinkowskiSpace) 0 = s := rfl
  have hs1 : (![s, s, 0, 0] : MinkowskiSpace) 1 = s := rfl
  have hpt : NullRayEntropyDerivative.slicePoint s (e x) =
      CutWedgeRelativeEntropy.spacetimePoint s x := rfl
  have hT := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv m hm g f
    (CutWedgeRelativeEntropy.spacetimePoint s x)
  rw [hs0, hs1, hpt, classicalWaveStressEnergy_cut_eq, hT]
  rfl

theorem wedgeArakiEntropy_hasDerivAt_second
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    DifferentiableAt ℝ (wedgeArakiEntropy m hm f g) s ∧
    deriv (wedgeArakiEntropy m hm f g) s ≤ 0 ∧
    HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) s ∧
    deriv (deriv (wedgeArakiEntropy m hm f g)) s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) ∧
    0 ≤ deriv (deriv (wedgeArakiEntropy m hm f g)) s := by
  have hfun : wedgeArakiEntropy m hm f g =
      NullRayEntropyDerivative.poincareWedgeEnergy
        (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f) :=
    funext fun τ => (wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy hm f g τ).2
  rw [hfun]
  have hdec : NullRayEntropyDerivative.HasLocallyUniformSliceDecay
      (NullRayEntropyDerivative.pullbackScalar (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWave m hm f)) := by
    rw [classicalWave_pullback_eq m hm g f]
    exact classicalWave_hasLocallyUniformSliceDecay m hm (poincareActTestFn g⁻¹ f)
  have hmain := NullRayEntropyDerivative.kleinGordon_poincareCover_nullRay_secondDeriv g
    (classicalWave_isKleinGordon m hm f) hdec s
  exact ⟨hmain.1.differentiableAt, hmain.1.deriv ▸ hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2⟩

theorem wedgeArakiEntropy_antitone
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4) (g : PoincareCover) :
    Antitone (wedgeArakiEntropy m hm f g) := by
  have hfun : wedgeArakiEntropy m hm f g =
      NullRayEntropyDerivative.poincareWedgeEnergy
        (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f) :=
    funext fun τ => (wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy hm f g τ).2
  rw [hfun]
  have hdec : NullRayEntropyDerivative.HasLocallyUniformSliceDecay
      (NullRayEntropyDerivative.pullbackScalar (NullRayEntropyDerivative.poincareCoverToGroup g)
        (ClassicalWaveModularEnergy.classicalWave m hm f)) := by
    rw [classicalWave_pullback_eq m hm g f]
    exact classicalWave_hasLocallyUniformSliceDecay m hm (poincareActTestFn g⁻¹ f)
  exact NullRayEntropyDerivative.kleinGordon_poincareCover_nullRay_antitone g
    (classicalWave_isKleinGordon m hm f) hdec

theorem hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : ConvergentAreaPerturbation h) (g : PoincareCover) (s : ℝ) :
    HasDerivAt (deriv (poincareFirstOrderArea h g))
      (LinearizedAreaIdentity.areaAccel h g s) s ∧
    deriv (deriv (poincareFirstOrderArea h g)) s =
      LinearizedAreaIdentity.areaAccel h g s := by
  have hpb_smooth := smooth_pullbackPerturbation_aux g hh.admissible.smooth
  let F : (Fin 4 → ℝ) → ℝ := fun z =>
    LinearizedAreaIdentity.pullbackPerturbation g h z 2 2 +
      LinearizedAreaIdentity.pullbackPerturbation g h z 3 3
  have hF_smooth : ContDiff ℝ ∞ F :=
    (contDiffOn_univ.1 (hpb_smooth 2 2)).add (contDiffOn_univ.1 (hpb_smooth 3 3))
  obtain ⟨δ, B₁, B₂, hδ, hB₁, hB₂, hdom1, hdom2⟩ := hh.plane_area_deriv_dominated g s
  have hint0 : Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
        LinearizedAreaIdentity.pullbackPerturbation g h
          (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) := by
    simpa only [edgePoint_zero_eq_stdEdgeParam] using hh.plane_area_integrable g s
  have hnd1 : ∀ τ ∈ Set.Ioo (s - δ) (s + δ), ∀ y : Fin 2 → ℝ,
      |LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.edgePoint 0 τ y)| ≤ B₁ y :=
    fun τ hτ y => by
      rw [← deriv_comp_stdEdgeParam hF_smooth τ y]
      exact hdom1 τ hτ y
  have hnd2 : ∀ τ ∈ Set.Ioo (s - δ) (s + δ), ∀ y : Fin 2 → ℝ,
      |LinearizedAreaIdentity.nullDeriv (LinearizedAreaIdentity.nullDeriv F)
        (LinearizedAreaIdentity.edgePoint 0 τ y)| ≤ B₂ y :=
    fun τ hτ y => by
      rw [← second_deriv_comp_stdEdgeParam hF_smooth τ y]
      exact hdom2 τ hτ y
  have hsec := LinearizedAreaIdentity.hasDerivAt_second_firstOrderArea
    hpb_smooth 0 hδ hint0 hB₁ hB₂ hnd1 hnd2
  rw [← LinearizedAreaIdentity.areaAccel_eq_areaSecondDeriv_pullback
    hh.admissible.smooth g s] at hsec
  exact hsec

end EntropyAndAreaBridges

section MainEquivalenceTheorems

theorem coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
  have hT_smooth : Smooth Set.univ T :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f
  have hT_symm : ∀ x, (T x)ᵀ = T x :=
    NullRayEntropyDerivative.canonicalScalarStressEnergy_symm (2 * Real.pi * m)
      (ClassicalWaveModularEnergy.classicalWave m hm f)
  have hT_cons : ∀ x : MinkowskiSpace, ∀ ν : Fin 4,
      PlanesToLinearizedEinstein.flatDiv T ν x = 0 := fun x ν => by
    rw [PlanesToLinearizedEinstein.flatDiv_eq_minkowski_divergence
      isOpen_univ hT_smooth (mem_univ x) ν]
    exact ClassicalWaveModularEnergy.classicalWaveStressEnergy_conserved m hm f x ν
  have hEq := PlanesToLinearizedEinstein.linearized_einstein_iff_poincare_edge_integral_eq
    hh.smooth hh.symm hT_smooth hT_symm hT_cons (8 * Real.pi * G)
    hh.ricci_null_hyperplane_integrable
    (classicalWaveStressEnergy_null_hyperplane_integrable m hm f)
    (linRicci_plane_integrable_of_admissible hh)
    (classicalWaveStressEnergy_plane_integrable m hm f)
    (exists_joint_decay_seq hm hh f)
  have h4G : (4 * G : ℝ) ≠ 0 := by positivity
  have hstep1 :
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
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
    refine forall₂_congr fun g s => ?_
    have hS := (wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.1
    have hA := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh g s
    rw [poincareEdgeParam_planes_eq, poincareNullDir_planes_eq, linRicciMatrix_planes_eq, hS, hA]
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

theorem coherent_araki_entropy_areaAccel_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
      HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
        (-(LinearizedAreaIdentity.areaAccel h g s / (4 * G))) s ∧
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  have hbase :=
    coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f
  constructor
  · intro hL
    exact hbase.mp fun g s => (hL g s).2.2
  · intro hR g s
    have h0 := hbase.mpr hR g s
    have hfin := (wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy hm f g s).1
    have hhd := (wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.1
    have hd_eq : 2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) =
        -(LinearizedAreaIdentity.areaAccel h g s / (4 * G)) := by
      rw [← (wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.1]
      linarith
    rw [hd_eq] at hhd
    exact ⟨hfin, hhd, h0⟩

theorem coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
        (8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) 0) := by
  have hbase :=
    coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f
  refine hbase.trans ?_
  refine forall₃_congr fun x a b => ?_
  have hd := hasDerivAt_einsteinMatrix_perturbed isOpen_univ hh.smooth (fun y _ => hh.symm y)
    (mem_univ x) a b
  constructor
  · intro heq
    rwa [heq] at hd
  · intro hd'
    exact hd.unique hd'

theorem coherent_araki_entropy_convergent_area_iff_linearized_einstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : ConvergentAreaPerturbation h) (f : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
      HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
        (-(deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G))) s ∧
      HasDerivAt (deriv (poincareFirstOrderArea h g))
        (LinearizedAreaIdentity.areaAccel h g s) s ∧
      deriv (deriv (wedgeArakiEntropy m hm f g)) s +
        deriv (deriv (poincareFirstOrderArea h g)) s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  have hbase := coherent_araki_entropy_areaAccel_iff_linearized_einstein hm hG hh.admissible f
  refine (forall₂_congr fun g s => ?_).trans hbase
  have harea := hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel hh g s
  rw [harea.2]
  constructor
  · rintro ⟨hfin, hhdS, _, h0⟩
    exact ⟨hfin, hhdS, h0⟩
  · rintro ⟨hfin, hhdS, h0⟩
    exact ⟨hfin, hhdS, harea.1, h0⟩

end MainEquivalenceTheorems

section WitnessesAndControls

theorem exists_nonzero_wave_admissible_araki_einstein_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (wedgeArakiEntropy m hm f g))
          (-(LinearizedAreaIdentity.areaAccel h g s / (4 * G))) s ∧
        deriv (deriv (wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x a b)
          (8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) 0) := by
  obtain ⟨f, h, hf_ne, hwave, hT00, hadm_ex, hharm, hEin, hG00, hh_ne⟩ :=
    LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution m hm G hG
  rw [classicalWave_existence_eq] at hwave
  rw [classicalWaveStressEnergy_existence_eq] at hT00 hEin
  have hadm : LinearizedAreaIdentity.AdmissiblePerturbation h := admissible_of_existence hadm_ex
  have haraki :=
    (coherent_araki_entropy_areaAccel_iff_linearized_einstein hm hG hadm f).mpr hEin
  have hfirst :=
    (coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix hm hG hadm f).mp
      fun g s => (haraki g s).2.2
  exact ⟨f, h, hf_ne, hwave, hT00, hadm, hharm, hG00, hh_ne, hEin, haraki, hfirst⟩

theorem nonzero_wave_admissible_araki_einstein_unit_witness :
    ∃ (f : SchwartzSpace4) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, ClassicalWaveModularEnergy.classicalWave 1 one_pos f x ≠ 0) ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∀ x μ, lorenzDiv h μ x = 0) ∧
      (∃ x, 0 < linEinstein h 0 0 x) ∧
      (∃ x, h x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos f x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData 1 one_pos (g * ts) f) < ⊤ ∧
        HasDerivAt (deriv (wedgeArakiEntropy 1 one_pos f g))
          (-(LinearizedAreaIdentity.areaAccel h g s / (4 * 1))) s ∧
        deriv (deriv (wedgeArakiEntropy 1 one_pos f g)) s +
          LinearizedAreaIdentity.areaAccel h g s / (4 * 1) = 0) := by
  obtain ⟨f, h, hf_ne, hwave, hT00, hadm, hharm, hG00, hh_ne, hEin, haraki, _⟩ :=
    exists_nonzero_wave_admissible_araki_einstein_witness one_pos one_pos
  exact ⟨f, h, hf_ne, hwave, hT00, hadm, hharm, hG00, hh_ne, hEin, haraki⟩

theorem empty_case_localized_vacuum_gw_araki_einstein_witness :
    LinearizedAreaIdentity.AdmissiblePerturbation LinearizedEinsteinExistence.localizedVacuumGW ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
        8 * Real.pi * 1 *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
        LinearizedAreaIdentity.areaAccel LinearizedEinsteinExistence.localizedVacuumGW g s /
          (4 * 1) = 0) := by
  obtain ⟨hadm_ex, _, hEin, hRiem⟩ :=
    LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_unit_witness
  have hadm := admissible_of_existence hadm_ex
  have hEin1 : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
        8 * Real.pi * 1 *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b := fun x a b => by
    have h1 := hEin x a b
    rw [classicalWaveStressEnergy_existence_eq] at h1
    simpa only [mul_one] using h1
  have haraki :=
    (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      one_pos one_pos hadm 0).mpr hEin1
  exact ⟨hadm, hRiem, hEin1, haraki⟩

theorem admissible_one_over_r_false_instance_witness :
    LinearizedAreaIdentity.AdmissiblePerturbation
        LinearizedAreaIdentity.smoothedNewtonianPerturbation ∧
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      LinearizedAreaIdentity.smoothedNewtonianPerturbation
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 2 2 +
        LinearizedAreaIdentity.smoothedNewtonianPerturbation
          (LinearizedAreaIdentity.stdEdgeParam 0 y) 3 3) ∧
    LinearizedAreaIdentity.areaAccel LinearizedAreaIdentity.smoothedNewtonianPerturbation 1 0 < 0 ∧
    ¬ (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
          LinearizedAreaIdentity.areaAccel
            LinearizedAreaIdentity.smoothedNewtonianPerturbation g s / (4 * 1) = 0) ∧
    ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein LinearizedAreaIdentity.smoothedNewtonianPerturbation a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b) := by
  obtain ⟨hadm, hnotint, hneg, _⟩ := LinearizedAreaIdentity.smoothedNewtonian_admissible_witness
  have hS0 : deriv (deriv (wedgeArakiEntropy 1 one_pos 0 1)) 0 = 0 := by
    rw [(wedgeArakiEntropy_hasDerivAt_second one_pos 0 1 0).2.2.2.1]
    have hzero : (fun y : Fin 2 → ℝ =>
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0
            (LinearizedAreaIdentity.poincareEdgeParam 1 0 y))
          (LinearizedAreaIdentity.poincareNullDir 1)
          (LinearizedAreaIdentity.poincareNullDir 1)) = fun _ => 0 := by
      funext y
      rw [classicalWaveStressEnergy_zero_eq_zero]
      simp [quad]
    rw [hzero, integral_zero, mul_zero]
  have hnotS : ¬ (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
        LinearizedAreaIdentity.areaAccel LinearizedAreaIdentity.smoothedNewtonianPerturbation g s /
          (4 * 1) = 0) := by
    intro h0
    have h10 := h0 1 0
    rw [hS0, zero_add] at h10
    linarith
  have hnotE : ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein LinearizedAreaIdentity.smoothedNewtonianPerturbation a b x =
        8 * Real.pi * 1 *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b) := fun hE =>
    hnotS ((coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      one_pos one_pos hadm 0).mpr hE)
  exact ⟨hadm, hnotint, hneg, hnotS, hnotE⟩

theorem convergentArea_nonzero_pureGauge_true_instance_witness :
    ∃ ξ : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      ConvergentAreaPerturbation (LinearizedAreaIdentity.pureGauge ξ) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData 1 one_pos (g * ts) 0) < ⊤ ∧
        HasDerivAt (deriv (wedgeArakiEntropy 1 one_pos 0 g))
          (-(deriv (deriv (poincareFirstOrderArea (LinearizedAreaIdentity.pureGauge ξ) g)) s /
            (4 * 1))) s ∧
        HasDerivAt (deriv (poincareFirstOrderArea (LinearizedAreaIdentity.pureGauge ξ) g))
          (LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s) s ∧
        deriv (deriv (wedgeArakiEntropy 1 one_pos 0 g)) s +
          deriv (deriv (poincareFirstOrderArea (LinearizedAreaIdentity.pureGauge ξ) g)) s /
            (4 * 1) = 0) := by
  obtain ⟨ξ, hξ, hsupp, hne, _, _⟩ := LinearizedAreaIdentity.compactGauge_nonzero_witness
  have hconv := convergentAreaPerturbation_pureGauge hξ hsupp
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
        8 * Real.pi * 1 *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos 0 x a b := fun x a b => by
    rw [classicalWaveStressEnergy_zero_eq_zero]
    unfold linEinstein linScalarCurvature
    simp [LinearizedAreaIdentity.linRicci_pureGauge_eq_zero hξ]
  have haraki :=
    (coherent_araki_entropy_convergent_area_iff_linearized_einstein
      one_pos one_pos hconv 0).mpr hEin
  exact ⟨ξ, hξ, hsupp, hne, hconv, hEin, haraki⟩

end WitnessesAndControls

assert_no_sorry wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
assert_no_sorry wedgeArakiEntropy_hasDerivAt_second
assert_no_sorry wedgeArakiEntropy_antitone
assert_no_sorry hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel
assert_no_sorry coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
assert_no_sorry coherent_araki_entropy_areaAccel_iff_linearized_einstein
assert_no_sorry coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix
assert_no_sorry coherent_araki_entropy_convergent_area_iff_linearized_einstein
assert_no_sorry exists_nonzero_wave_admissible_araki_einstein_witness
assert_no_sorry nonzero_wave_admissible_araki_einstein_unit_witness
assert_no_sorry empty_case_localized_vacuum_gw_araki_einstein_witness
assert_no_sorry admissible_one_over_r_false_instance_witness
assert_no_sorry convergentArea_nonzero_pureGauge_true_instance_witness

assert_pure_kernel poincareFirstOrderArea
assert_pure_kernel wedgeArakiEntropy
assert_pure_kernel wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
assert_pure_kernel wedgeArakiEntropy_hasDerivAt_second
assert_pure_kernel wedgeArakiEntropy_antitone
assert_pure_kernel hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel
assert_pure_kernel coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
assert_pure_kernel coherent_araki_entropy_areaAccel_iff_linearized_einstein
assert_pure_kernel coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix
assert_pure_kernel coherent_araki_entropy_convergent_area_iff_linearized_einstein
assert_pure_kernel exists_nonzero_wave_admissible_araki_einstein_witness
assert_pure_kernel nonzero_wave_admissible_araki_einstein_unit_witness
assert_pure_kernel empty_case_localized_vacuum_gw_araki_einstein_witness
assert_pure_kernel admissible_one_over_r_false_instance_witness
assert_pure_kernel convergentArea_nonzero_pureGauge_true_instance_witness

assert_statement_coupled wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
  [arakiRelativeEntropy, CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    NullRayEntropyDerivative.poincareWedgeEnergy,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled wedgeArakiEntropy_hasDerivAt_second
  [wedgeArakiEntropy, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedAreaIdentity.poincareEdgeParam, LinearizedAreaIdentity.poincareNullDir, quad]
assert_statement_coupled wedgeArakiEntropy_antitone
  [wedgeArakiEntropy]
assert_statement_coupled hasDerivAt_second_poincareFirstOrderArea_eq_areaAccel
  [ConvergentAreaPerturbation, poincareFirstOrderArea, LinearizedAreaIdentity.areaAccel]
assert_statement_coupled coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
  [LinearizedAreaIdentity.AdmissiblePerturbation, wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled coherent_araki_entropy_areaAccel_iff_linearized_einstein
  [LinearizedAreaIdentity.AdmissiblePerturbation, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled coherent_araki_entropy_areaAccel_iff_firstOrder_einsteinMatrix
  [LinearizedAreaIdentity.AdmissiblePerturbation, wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, einsteinMatrix, perturbedMetric,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled coherent_araki_entropy_convergent_area_iff_linearized_einstein
  [ConvergentAreaPerturbation, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    poincareFirstOrderArea, LinearizedAreaIdentity.areaAccel, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled exists_nonzero_wave_admissible_araki_einstein_witness
  [ClassicalWaveModularEnergy.classicalWave, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedAreaIdentity.AdmissiblePerturbation, lorenzDiv, linEinstein, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, einsteinMatrix, perturbedMetric]
assert_statement_coupled nonzero_wave_admissible_araki_einstein_unit_witness
  [ClassicalWaveModularEnergy.classicalWave, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedAreaIdentity.AdmissiblePerturbation, lorenzDiv, linEinstein, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel]
assert_statement_coupled empty_case_localized_vacuum_gw_araki_einstein_witness
  [LinearizedAreaIdentity.AdmissiblePerturbation, LinearizedEinsteinExistence.localizedVacuumGW,
    linRiemann, linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel]
assert_statement_coupled admissible_one_over_r_false_instance_witness
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    LinearizedAreaIdentity.smoothedNewtonianPerturbation, LinearizedAreaIdentity.areaAccel,
    wedgeArakiEntropy, linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy]
assert_statement_coupled convergentArea_nonzero_pureGauge_true_instance_witness
  [LinearizedAreaIdentity.pureGauge, ConvergentAreaPerturbation, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy, arakiRelativeEntropy,
    CutWedgeRelativeEntropy.poincareWedgeCutRelativeData, wedgeArakiEntropy,
    poincareFirstOrderArea, LinearizedAreaIdentity.areaAccel]

end PhysProof.CoherentEntropyAreaEinsteinEquiv
