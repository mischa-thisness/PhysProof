import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Entropy-Area-Einstein Controls — Coherent Araki controls: improved-tensor failure, Wald shift, pure gauge, vacuum GW, wrong coupling, uncut ambiguity; flat 4D linearized gravity, free scalar, area 1/4G assumed. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.PauliJordan
open PhysProof.BoseFockSpace
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped ContDiff ComplexConjugate

namespace PhysProof.EntropyAreaControls

section Definitions

def improvementTerm (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    minkowskiMat a b * flatDalembertian (fun y => (φ y) ^ 2) x -
      pd a (pd b (fun y => (φ y) ^ 2)) x

def improvedScalarStress (M ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  NullRayEntropyDerivative.canonicalScalarStressEnergy M φ x + ξ • improvementTerm φ x

def conformalPerturb (ψ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ψ x • minkowskiMat

def waldCorrection (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ *
    ∫ y : Fin 2 → ℝ, (φ (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2

def waldCorrectionAccel (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ *
    ∫ y : Fin 2 → ℝ,
      deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s

def alignedPlusPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 2 ∧ j = 2 then 1 else if i = 3 ∧ j = 3 then -1 else 0

def alignedCrossPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

def alignedTTPlaneWave (fPlus fCross : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fPlus (x 0 - x 1) • alignedPlusPol + fCross (x 0 - x 1) • alignedCrossPol

def poincareShiftedWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g (shiftedRindlerWedge (s • LinearizedAreaIdentity.stdNullVec))

def poincareOppositeWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g
    (CutWedgeRelativeEntropy.shiftedLeftRindlerWedge (s • LinearizedAreaIdentity.stdNullVec))

def poincareShiftedWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) (s : ℝ) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareShiftedWedge g s))

end Definitions

section PrivateInfrastructure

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

private theorem canonicalScalarStressEnergy_eq_classicalWaveStressEnergy
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    NullRayEntropyDerivative.canonicalScalarStressEnergy (2 * Real.pi * m)
        (ClassicalWaveModularEnergy.classicalWave m hm f) x =
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x := rfl

private theorem minkowskiMat_inv_four :
    (minkowskiMat (d := 4))⁻¹ = minkowskiMat :=
  Matrix.inv_eq_right_inv minkowskiMat_mul_self

private theorem minkowskiMat_symm_entry (a b : Fin 4) :
    minkowskiMat (d := 4) b a = minkowskiMat (d := 4) a b := by
  fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]

private theorem lorentz_transpose_mul_minkowskiMat (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * minkowskiMat (d := 4) * Λ.val = minkowskiMat (d := 4) := by
  rw [PlanesToLinearizedEinstein.minkowskiMat_four_eq_minkowskiMetric]
  exact Λ.prop.1

private theorem quad_minkowskiMat_poincareNullDir (g : PoincareCover) :
    quad (minkowskiMat (d := 4))
      (LinearizedAreaIdentity.poincareNullDir g)
      (LinearizedAreaIdentity.poincareNullDir g) = 0 := by
  rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
  exact (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal g).1

private theorem quad_linEinstein_eq_linRicci_null
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x k : Fin 4 → ℝ)
    (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    quad (LinearizedAreaIdentity.linEinsteinMatrix h x) k k =
      quad (LinearizedAreaIdentity.linRicciMatrix h x) k k := by
  have hmat : LinearizedAreaIdentity.linEinsteinMatrix h x =
      LinearizedAreaIdentity.linRicciMatrix h x -
        (linScalarCurvature h x / 2) • minkowskiMat (d := 4) := by
    ext a b
    simp [LinearizedAreaIdentity.linEinsteinMatrix, LinearizedAreaIdentity.linRicciMatrix,
      linEinstein]
  rw [hmat]
  unfold quad
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change k ⬝ᵥ (LinearizedAreaIdentity.linRicciMatrix h x *ᵥ k) -
      (linScalarCurvature h x / 2) * quad (minkowskiMat (d := 4)) k k = _
  rw [hk, mul_zero, sub_zero]

private theorem pullbackPerturbation_one (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation (0, 1) h = h := by
  ext x a b
  simp [LinearizedAreaIdentity.pullbackPerturbation, map_one, RestrictedLorentzGroup.one_val]

private theorem pullbackPerturbation_zero (g : PoincareCover) :
    LinearizedAreaIdentity.pullbackPerturbation g
      (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext x a b
  simp [LinearizedAreaIdentity.pullbackPerturbation]

private theorem pullbackPerturbation_add (g : PoincareCover)
    (h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation g (fun y => h₁ y + h₂ y) x =
      LinearizedAreaIdentity.pullbackPerturbation g h₁ x +
        LinearizedAreaIdentity.pullbackPerturbation g h₂ x := by
  unfold LinearizedAreaIdentity.pullbackPerturbation
  simp [Matrix.mul_add, Matrix.add_mul]

private theorem pullbackPerturbation_sub (g : PoincareCover)
    (h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation g (fun y => h₁ y - h₂ y) x =
      LinearizedAreaIdentity.pullbackPerturbation g h₁ x -
        LinearizedAreaIdentity.pullbackPerturbation g h₂ x := by
  unfold LinearizedAreaIdentity.pullbackPerturbation
  simp [Matrix.mul_sub, Matrix.sub_mul]

private theorem pullbackPerturbation_conformal (g : PoincareCover)
    (ψ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    LinearizedAreaIdentity.pullbackPerturbation g (conformalPerturb ψ) x =
      conformalPerturb (fun y => ψ (lorentzAction (sl2c_to_lorentz g.2) y + g.1)) x := by
  dsimp only [LinearizedAreaIdentity.pullbackPerturbation, conformalPerturb, lorentzAction]
  rw [Matrix.mul_smul, Matrix.smul_mul, lorentz_transpose_mul_minkowskiMat]

private theorem smooth_pullbackPerturbation (g : PoincareCover)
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
    contDiff_const.mul ((contDiffOn_univ.mp (hh α β)).comp haff)).contDiffOn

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

private theorem linRiemann_smul (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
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

private theorem linRicci_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => h₁ y + h₂ y) b d x = linRicci h₁ b d x + linRicci h₂ b d x := by
  unfold linRicci
  simp only [linRiemann_add hh₁ hh₂, Finset.sum_add_distrib]

private theorem linRicci_smul (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => r • h y) b d x = r * linRicci h b d x := by
  unfold linRicci
  simp only [linRiemann_smul r hh, Finset.mul_sum]

private theorem linEinstein_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (fun y => h₁ y + h₂ y) b d x =
      linEinstein h₁ b d x + linEinstein h₂ b d x := by
  unfold linEinstein linScalarCurvature
  simp only [linRicci_add hh₁ hh₂, mul_add, Finset.sum_add_distrib]
  ring

private theorem linEinstein_smul (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (b d : Fin 4) (x : Fin 4 → ℝ) :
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

private theorem linEinstein_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (fun y => h₁ y - h₂ y) b d x =
      linEinstein h₁ b d x - linEinstein h₂ b d x := by
  have hsub : (fun y => h₁ y - h₂ y) = fun y => h₁ y + (-1 : ℝ) • h₂ y := by
    ext y a b'; simp [sub_eq_add_neg]
  have hneg : Smooth Set.univ (fun y => (-1 : ℝ) • h₂ y) := fun i j => contDiffOn_const.mul (hh₂ i j)
  rw [hsub, linEinstein_add hh₁ hneg, linEinstein_smul (-1) hh₂]
  ring

private theorem linEinstein_zero (b d : Fin 4) (x : Fin 4 → ℝ) :
    linEinstein (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) b d x = 0 := by
  have hz : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
      fun y => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) y := by
    ext y a b'; simp
  have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
    fun _ _ => contDiffOn_const
  rw [hz, linEinstein_smul 0 hzero, zero_mul]

private theorem admissible_zero :
    LinearizedAreaIdentity.AdmissiblePerturbation
      (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ => Matrix.transpose_zero, fun _ _ => ⟨0, ?_⟩, ?_⟩
  · intro y a b c d
    have h0 : pd d (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 d
    change |pd c (fun _ => (0 : ℝ)) _| ≤ _ ∧ |pd c (pd d (fun _ => (0 : ℝ))) _| ≤ _
    rw [h0, pd_const, abs_zero, zero_div, zero_div]
    exact ⟨le_rfl, le_rfl⟩
  · intro g
    have h0 : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix 0
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext z
      have hrm : LinearizedAreaIdentity.linRicciMatrix 0
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) = 0 := by
        ext a b
        have hz : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
            fun y => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) y := by
          ext y i j; simp
        have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
          fun _ _ => contDiffOn_const
        change linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) a b _ = 0
        rw [hz, linRicci_smul 0 hzero, zero_mul]
      rw [hrm]
      simp [quad]
    rw [h0]
    exact integrable_zero _ _ _

private theorem admissible_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₁ x + h₂ x) := by
  refine ⟨hh₁.smooth.add hh₂.smooth, fun x => by simp [Matrix.transpose_add, hh₁.symm, hh₂.symm],
    fun g s => ?_, fun g => ?_⟩
  · obtain ⟨C₁, hC₁⟩ := hh₁.plane_deriv_decay g s
    obtain ⟨C₂, hC₂⟩ := hh₂.plane_deriv_decay g s
    refine ⟨C₁ + C₂, fun y a b c d => ?_⟩
    have hpd1 : pd c (fun z => (h₁ z + h₂ z) a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        pd c (fun z => h₁ z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) +
          pd c (fun z => h₂ z a b) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b)
        (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b) c
    have hpd2 : pd c (pd d (fun z => (h₁ z + h₂ z) a b))
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        pd c (pd d (fun z => h₁ z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) +
          pd c (pd d (fun z => h₂ z a b)) (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have h1 : pd d (fun z => (h₁ z + h₂ z) a b) =
          fun z => pd d (fun w => h₁ w a b) z + pd d (fun w => h₂ w a b) z := by
        ext z
        exact pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b)
          (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_add
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₁.smooth a b) d) (mem_univ _))
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₂.smooth a b) d) (mem_univ _))]
    constructor
    · rw [hpd1, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ y a b c d).1 (hC₂ y a b c d).1)
    · rw [hpd2, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC₁ y a b c d).2 (hC₂ y a b c d).2)
  · have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun w => h₁ w + h₂ w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z =>
          quad (LinearizedAreaIdentity.linRicciMatrix h₁
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) +
          quad (LinearizedAreaIdentity.linRicciMatrix h₂
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun w => h₁ w + h₂ w)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          LinearizedAreaIdentity.linRicciMatrix h₁
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) +
          LinearizedAreaIdentity.linRicciMatrix h₂
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) := by
        ext a b
        exact linRicci_add hh₁.smooth hh₂.smooth a b _
      rw [hmat]
      simp [quad, Matrix.add_mulVec, dotProduct_add]
    rw [hfun]
    exact (hh₁.ricci_null_hyperplane_integrable g).add (hh₂.ricci_null_hyperplane_integrable g)

private theorem admissible_smul (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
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
        ext z; exact pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_const_mul r
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh.smooth a b) d) (mem_univ _))]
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

private theorem admissible_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₁ x - h₂ x) := by
  have heq : (fun x => h₁ x - h₂ x) = fun x => h₁ x + (-1 : ℝ) • h₂ x := by
    ext x a b; simp [sub_eq_add_neg]
  rw [heq]
  exact admissible_add hh₁ (admissible_smul (-1) hh₂)

private theorem hasDerivAt_poincareEdge (g : PoincareCover) (y : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => LinearizedAreaIdentity.poincareEdgeParam g τ y)
      (LinearizedAreaIdentity.poincareNullDir g) s := by
  have hstd : HasDerivAt (fun τ : ℝ => LinearizedAreaIdentity.stdEdgeParam τ y)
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
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap
  have haff : HasFDerivAt (fun v : Fin 4 → ℝ => lorentzAction (sl2c_to_lorentz g.2) v + g.1)
      L (LinearizedAreaIdentity.stdEdgeParam s y) :=
    L.hasFDerivAt.add_const g.1
  exact haff.comp_hasDerivAt s hstd

private theorem deriv_poincareEdge {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : PoincareCover) (y : Fin 2 → ℝ) (s : ℝ) :
    deriv (fun τ : ℝ => f (LinearizedAreaIdentity.poincareEdgeParam g τ y)) s =
      ∑ a : Fin 4,
        LinearizedAreaIdentity.poincareNullDir g a *
          pd a f (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
  have hcomp := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    (hasDerivAt_poincareEdge g y s)
  have hd : deriv (fun τ : ℝ => f (LinearizedAreaIdentity.poincareEdgeParam g τ y)) s =
      (fderiv ℝ f (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g) := hcomp.deriv
  rw [hd]
  have hv : LinearizedAreaIdentity.poincareNullDir g =
      ∑ a : Fin 4, LinearizedAreaIdentity.poincareNullDir g a • (Pi.single a (1 : ℝ) : Fin 4 → ℝ) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai; simp [Pi.single_eq_of_ne (Ne.symm hai)]
    · simp
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, pd]

private theorem deriv_deriv_poincareEdge {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : PoincareCover) (y : Fin 2 → ℝ) (s : ℝ) :
    deriv (deriv (fun τ : ℝ => f (LinearizedAreaIdentity.poincareEdgeParam g τ y))) s =
      ∑ a : Fin 4, ∑ b : Fin 4,
        LinearizedAreaIdentity.poincareNullDir g a * LinearizedAreaIdentity.poincareNullDir g b *
          pd a (pd b f) (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
  have h1 : deriv (fun τ : ℝ => f (LinearizedAreaIdentity.poincareEdgeParam g τ y)) =
      fun τ => ∑ b : Fin 4,
        LinearizedAreaIdentity.poincareNullDir g b *
          pd b f (LinearizedAreaIdentity.poincareEdgeParam g τ y) :=
    funext fun τ => deriv_poincareEdge hf g y τ
  have hpdf : ∀ b : Fin 4, ContDiff ℝ ∞ (pd b f) := fun b =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn b)
  have hcurve : ContDiff ℝ ∞ (fun τ : ℝ => LinearizedAreaIdentity.poincareEdgeParam g τ y) := by
    have hstd : ContDiff ℝ ∞ (fun τ : ℝ => LinearizedAreaIdentity.stdEdgeParam τ y) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_id
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.contDiff.comp hstd).add
      contDiff_const
  have hd_b : ∀ b : Fin 4, HasDerivAt
      (fun τ : ℝ => LinearizedAreaIdentity.poincareNullDir g b *
        pd b f (LinearizedAreaIdentity.poincareEdgeParam g τ y))
      (LinearizedAreaIdentity.poincareNullDir g b *
        ∑ a : Fin 4, LinearizedAreaIdentity.poincareNullDir g a *
          pd a (pd b f) (LinearizedAreaIdentity.poincareEdgeParam g s y)) s := fun b => by
    have hdb : HasDerivAt (fun τ : ℝ => pd b f (LinearizedAreaIdentity.poincareEdgeParam g τ y))
        (deriv (fun τ : ℝ => pd b f (LinearizedAreaIdentity.poincareEdgeParam g τ y)) s) s :=
      (((hpdf b).comp hcurve).differentiable (by simp) s).hasDerivAt
    rw [deriv_poincareEdge (hpdf b) g y s] at hdb
    exact hdb.const_mul (LinearizedAreaIdentity.poincareNullDir g b)
  rw [h1, (HasDerivAt.fun_sum fun b _ => hd_b b).deriv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem areaAccel_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel (fun x => h₁ x + h₂ x) g s =
      LinearizedAreaIdentity.areaAccel h₁ g s + LinearizedAreaIdentity.areaAccel h₂ g s := by
  have hsum := admissible_add hh₁ hh₂
  have h1 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh₁ g s
  have h2 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh₂ g s
  have h3 := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hsum g s
  have hint : ∀ {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ},
      LinearizedAreaIdentity.AdmissiblePerturbation h →
      Integrable (fun y : Fin 2 → ℝ =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) := by
    intro h hh
    obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    let C₁ : ℝ := max C 0
    let k := LinearizedAreaIdentity.poincareNullDir g
    have haff : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_apply 0
          · exact continuous_apply 1
      exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    have hric_cont : Continuous (LinearizedAreaIdentity.linRicciMatrix h) :=
      continuous_pi fun b => continuous_pi fun d =>
        continuousOn_univ.mp
          (PlanesToLinearizedEinstein.smooth_linRicciMatrix isOpen_univ hh.smooth b d).continuousOn
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) := by
      have heq : (fun y : Fin 2 → ℝ =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) =
          fun y => ∑ a : Fin 4, ∑ b : Fin 4,
            k a * (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g s y) a b * k b) := by
        funext y; simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact continuous_const.mul
        (((continuous_apply b).comp ((continuous_apply a).comp (hric_cont.comp haff))).mul
          continuous_const)
    have hcube : Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
      have h0 := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3)
        (by simp; norm_num)
      refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      have hpos : 0 < 1 + ‖y‖ := by positivity
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast, one_div]
    refine (hcube.const_mul (128 * ‖k‖ ^ 2 * C₁)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    let x := LinearizedAreaIdentity.poincareEdgeParam g s y
    have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have hpd2 : ∀ a b c d : Fin 4, |pd c (pd d (fun z => h z a b)) x| ≤ C₁ / (1 + ‖y‖) ^ 3 :=
      fun a b c d => (hC y a b c d).2.trans (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
    have hmink (a : Fin 4) : |minkowskiMat (d := 4) a a| = 1 := by
      fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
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
              (pd a (pd b (fun z => h z d a)) x) (pd a (pd a (fun z => h z d b)) x)
            have b1 := hpd2 d a a b; have b2 := hpd2 d b a a
            have b3 := hpd2 a a d b; have b4 := hpd2 a b d a
            linarith
        _ = 8 * (C₁ / (1 + ‖y‖) ^ 3) := by simp; ring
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
      _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ‖k‖ * (8 * (C₁ / (1 + ‖y‖) ^ 3) * ‖k‖) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (hk_bd a)
            (mul_le_mul (hric_bd a b) (hk_bd b) (abs_nonneg _) (by positivity))
            (by positivity) (norm_nonneg k)
      _ = 128 * ‖k‖ ^ 2 * C₁ * (1 / (1 + ‖y‖) ^ 3) := by simp; ring
  have hpt : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix (fun x => h₁ x + h₂ x)
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun y =>
        quad (LinearizedAreaIdentity.linRicciMatrix h₁
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) +
        quad (LinearizedAreaIdentity.linRicciMatrix h₂
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
    funext y
    have hmat : LinearizedAreaIdentity.linRicciMatrix (fun x => h₁ x + h₂ x)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        LinearizedAreaIdentity.linRicciMatrix h₁ (LinearizedAreaIdentity.poincareEdgeParam g s y) +
        LinearizedAreaIdentity.linRicciMatrix h₂ (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      ext a b; exact linRicci_add hh₁.smooth hh₂.smooth a b _
    rw [hmat]; simp [quad, Matrix.add_mulVec, dotProduct_add]
  rw [hpt, integral_add (hint hh₁) (hint hh₂), h1, h2] at h3
  linarith

private theorem areaAccel_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel (fun x => h₁ x - h₂ x) g s =
      LinearizedAreaIdentity.areaAccel h₁ g s - LinearizedAreaIdentity.areaAccel h₂ g s := by
  have h1 : h₁ = fun x => (h₁ x - h₂ x) + h₂ x := by ext x a b; simp
  have hadd := areaAccel_add (admissible_sub hh₁ hh₂) hh₂ g s
  rw [← h1] at hadd
  linarith

private theorem areaAccel_zero (g : PoincareCover) (s : ℝ) :
    LinearizedAreaIdentity.areaAccel
      (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) g s = 0 := by
  have h := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel admissible_zero g s
  have hz : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix 0
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
    funext y
    have hrm : LinearizedAreaIdentity.linRicciMatrix 0
        (LinearizedAreaIdentity.poincareEdgeParam g s y) = 0 := by
      ext a b
      have h0 : (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) =
          fun z => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) z := by
        ext z i j; simp
      have hzero : Smooth Set.univ (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :=
        fun _ _ => contDiffOn_const
      change linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) a b _ = 0
      rw [h0, linRicci_smul 0 hzero, zero_mul]
    rw [hrm]; simp [quad]
  rw [hz, integral_zero] at h
  linarith

private theorem wedgeArakiEntropy_zero_eq_zero (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) :
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g s = 0 ∧
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s = 0 := by
  have hT0 : ∀ x, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x = 0 := by
    intro x
    have hw0 : ClassicalWaveModularEnergy.classicalWave m hm 0 = fun _ => 0 := by
      funext y
      unfold ClassicalWaveModularEnergy.classicalWave
        ClassicalWaveModularEnergy.classicalWaveFourier
      rw [massShellRestrictionFn_zero]
      simp
    ext a b
    unfold ClassicalWaveModularEnergy.classicalWaveStressEnergy scalarStressEnergy
      scalarKinetic ClassicalWaveModularEnergy.classicalMassPotential
    rw [hw0]
    simp [pd_const]
  have h1 : CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g s = 0 := by
    rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_finite_and_eq_poincareWedgeEnergy
      hm 0 g s).2]
    unfold NullRayEntropyDerivative.poincareWedgeEnergy
    simp [hT0, quad]
  have h2 : deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s = 0 := by
    rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm 0 g s).2.2.2.1]
    have hz : (fun y : Fin 2 → ℝ =>
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext y; rw [hT0]; simp [quad]
    rw [hz, integral_zero, mul_zero]
  exact ⟨h1, h2⟩

private def momentumSplitEquiv : Momentum ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

private theorem measurePreserving_momentumSplitEquiv :
    MeasurePreserving momentumSplitEquiv (volume : Measure Momentum)
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private theorem momentumSplitEquiv_symm_apply (s : ℝ) (y : Fin 2 → ℝ) :
    momentumSplitEquiv.symm (s, y) = WithLp.toLp 2 ![s, y 0, y 1] := by
  ext i
  fin_cases i <;> rfl

private def lightConeMap (M2 : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + M2) + t

private def lightConeDeriv (M2 : ℝ) (t : ℝ) : ℝ :=
  lightConeMap M2 t / Real.sqrt (t ^ 2 + M2)

private def lightConeInv (M2 : ℝ) (w : ℝ) : ℝ :=
  (w ^ 2 - M2) / (2 * w)

private theorem lightConeMap_pos {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    0 < lightConeMap M2 t := by
  unfold lightConeMap
  have h1 : t ^ 2 < t ^ 2 + M2 := by linarith
  have h2 : |t| < Real.sqrt (t ^ 2 + M2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) h1
  linarith [neg_abs_le t]

private theorem lightConeMap_hasDerivAt {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    HasDerivAt (lightConeMap M2) (lightConeDeriv M2 t) t := by
  have hpos : 0 < t ^ 2 + M2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + M2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const M2)
  have hsqrt := hsq.sqrt hpos.ne'
  have hsum : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + M2) + y)
      (2 * t / (2 * Real.sqrt (t ^ 2 + M2)) + 1) t :=
    hsqrt.add (hasDerivAt_id t)
  have hder : 2 * t / (2 * Real.sqrt (t ^ 2 + M2)) + 1 = lightConeDeriv M2 t := by
    unfold lightConeDeriv lightConeMap
    have hspos : 0 < Real.sqrt (t ^ 2 + M2) := Real.sqrt_pos.mpr hpos
    field_simp [hspos.ne']
    ring
  rw [← hder]
  exact hsum

private theorem lightConeMap_strictMono {M2 : ℝ} (hM2 : 0 < M2) :
    StrictMono (lightConeMap M2) :=
  strictMono_of_deriv_pos fun t => by
    rw [(lightConeMap_hasDerivAt hM2 t).deriv]
    exact div_pos (lightConeMap_pos hM2 t) (Real.sqrt_pos.mpr (by positivity))

private theorem lightConeMap_range {M2 : ℝ} (hM2 : 0 < M2) :
    lightConeMap M2 '' Set.univ = Ioi (0 : ℝ) := by
  ext w
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
  constructor
  · rintro ⟨t, rfl⟩
    exact lightConeMap_pos hM2 t
  · intro hw
    refine ⟨(w ^ 2 - M2) / (2 * w), ?_⟩
    unfold lightConeMap
    have hsq : ((w ^ 2 - M2) / (2 * w)) ^ 2 + M2 = ((w ^ 2 + M2) / (2 * w)) ^ 2 := by
      field_simp
      ring
    have hnonneg : 0 ≤ (w ^ 2 + M2) / (2 * w) := by positivity
    rw [hsq, Real.sqrt_sq hnonneg]
    field_simp
    ring

private theorem lightConeMap_inv_eq {M2 : ℝ} (hM2 : 0 < M2) (t : ℝ) :
    lightConeInv M2 (lightConeMap M2 t) = t := by
  have hu : 0 < Real.sqrt (t ^ 2 + M2) + t := lightConeMap_pos hM2 t
  unfold lightConeInv lightConeMap
  have hsq : Real.sqrt (t ^ 2 + M2) ^ 2 = t ^ 2 + M2 := Real.sq_sqrt (by positivity)
  have hnum : (Real.sqrt (t ^ 2 + M2) + t) ^ 2 - M2 = 2 * (Real.sqrt (t ^ 2 + M2) + t) * t := by
    nlinarith
  rw [hnum]
  field_simp [hu.ne']

private def lightConeWaveProfile (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (k : Momentum) : ℂ :=
  if 0 < k 0 then
    ((1 / (2 * k 0) : ℝ) : ℂ) *
      (starRingEnd ℂ) (massShellRestrictionFn m hm f
        (WithLp.toLp 2 ![(k 0 ^ 2 - (k 1 ^ 2 + k 2 ^ 2 + m ^ 2)) / (2 * k 0), k 1, k 2]))
  else 0

private theorem lightConeWaveProfile_measurable (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    Measurable (lightConeWaveProfile m hm f) := by
  unfold lightConeWaveProfile
  have h0 : Measurable (fun k : Momentum => k 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
  have h1 : Measurable (fun k : Momentum => k 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable
  have h2 : Measurable (fun k : Momentum => k 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
  have hset : MeasurableSet {k : Momentum | 0 < k 0} :=
    measurableSet_lt measurable_const h0
  refine Measurable.ite hset ?_ measurable_const
  refine (Complex.continuous_ofReal.measurable.comp
    (measurable_const.div (measurable_const.mul h0))).mul ?_
  refine Complex.continuous_conj.measurable.comp
    ((massShellRestrictionFn_continuous m hm f).measurable.comp ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ((h0.pow_const 2).sub (((h1.pow_const 2).add (h2.pow_const 2)).add measurable_const)).div
      (measurable_const.mul h0)
  · exact h1
  · exact h2

private theorem lightConeWaveProfile_integrable_and_memLp (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    Integrable (lightConeWaveProfile m hm f) volume ∧
      MemLp (lightConeWaveProfile m hm f) 2 volume := by
  have hmH := lightConeWaveProfile_measurable m hm f
  have hsplit := measurePreserving_momentumSplitEquiv
  have hlin (r : ℕ) (hr : r = 1 ∨ r = 2) :
      ∫⁻ k : Momentum, ‖lightConeWaveProfile m hm f k‖ₑ ^ r ≤
        ENNReal.ofReal (1 / (2 * m ^ r)) *
          ∫⁻ p : Momentum, ‖massShellRestrictionFn m hm f p‖ₑ ^ r := by
    rw [← hsplit.symm.lintegral_comp_emb momentumSplitEquiv.symm.measurableEmbedding]
    rw [lintegral_prod_symm (fun a : ℝ × (Fin 2 → ℝ) =>
        ‖lightConeWaveProfile m hm f (momentumSplitEquiv.symm a)‖ₑ ^ r)
      ((hmH.comp momentumSplitEquiv.symm.measurable).eNorm.pow_const r).aemeasurable]
    rw [← hsplit.symm.lintegral_comp_emb momentumSplitEquiv.symm.measurableEmbedding]
    rw [lintegral_prod_symm (fun a : ℝ × (Fin 2 → ℝ) =>
        ‖massShellRestrictionFn m hm f (momentumSplitEquiv.symm a)‖ₑ ^ r)
      (((massShellRestrictionFn_continuous m hm f).measurable.comp
        momentumSplitEquiv.symm.measurable).eNorm.pow_const r).aemeasurable,
      ← lintegral_const_mul' (ENNReal.ofReal (1 / (2 * m ^ r))) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun pperp => ?_
    let M2 : ℝ := pperp 0 ^ 2 + pperp 1 ^ 2 + m ^ 2
    have hM2 : 0 < M2 := by positivity
    have hM2_ge : m ^ 2 ≤ M2 := by dsimp [M2]; nlinarith [sq_nonneg (pperp 0), sq_nonneg (pperp 1)]
    have hzero : ∫⁻ w in (Ioi (0 : ℝ))ᶜ,
        ‖lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi.compl fun w hw => ?_
      have hwnot : ¬ (0 < w) := hw
      have hval : lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp)) = 0 := by
        rw [momentumSplitEquiv_symm_apply]
        simp [lightConeWaveProfile, hwnot]
      rcases hr with rfl | rfl <;> simp [hval]
    have hsplit_int : ∫⁻ w : ℝ,
          ‖lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r =
        ∫⁻ w in Ioi (0 : ℝ),
          ‖lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))‖ₑ ^ r := by
      rw [← lintegral_add_compl _ measurableSet_Ioi, hzero, add_zero]
    rw [hsplit_int, ← lightConeMap_range hM2,
      lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (fun t _ => (lightConeMap_hasDerivAt hM2 t).hasDerivWithinAt)
        (lightConeMap_strictMono hM2).injective.injOn,
      Measure.restrict_univ,
      ← lintegral_const_mul' (ENNReal.ofReal (1 / (2 * m ^ r))) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have hpos := lightConeMap_pos hM2 t
    have hsr_pos : 0 < Real.sqrt (t ^ 2 + M2) := Real.sqrt_pos.mpr (by positivity)
    have hder_pos : 0 < lightConeDeriv M2 t := div_pos hpos hsr_pos
    have hpt : ‖lightConeWaveProfile m hm f
          (momentumSplitEquiv.symm (lightConeMap M2 t, pperp))‖ₑ =
        ENNReal.ofReal (1 / (2 * lightConeMap M2 t)) *
          ‖massShellRestrictionFn m hm f (momentumSplitEquiv.symm (t, pperp))‖ₑ := by
      rw [momentumSplitEquiv_symm_apply, momentumSplitEquiv_symm_apply]
      unfold lightConeWaveProfile
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hpos, ↓reduceIte]
      have hinv := lightConeMap_inv_eq hM2 t
      unfold lightConeInv at hinv
      change ‖((1 / (2 * lightConeMap M2 t) : ℝ) : ℂ) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f
            (WithLp.toLp 2 ![(lightConeMap M2 t ^ 2 - M2) / (2 * lightConeMap M2 t),
              pperp 0, pperp 1]))‖ₑ = _
      rw [hinv, eNorm_mul, eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, RCLike.nnNorm_conj]
      congr 1
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1
      ext
      simp [hpos.le]
    rw [hpt, mul_pow, ← mul_assoc, abs_of_pos hder_pos]
    have hcoef_le :
        ENNReal.ofReal (lightConeDeriv M2 t) *
            ENNReal.ofReal (1 / (2 * lightConeMap M2 t)) ^ r ≤
          ENNReal.ofReal (1 / (2 * m ^ r)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hder_pos.le]
      apply ENNReal.ofReal_le_ofReal
      rcases hr with rfl | rfl
      · unfold lightConeDeriv
        rw [pow_one, pow_one]
        have hsr_ge : m ≤ Real.sqrt (t ^ 2 + M2) := by
          rw [← Real.sqrt_sq hm.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hcancel : lightConeMap M2 t / Real.sqrt (t ^ 2 + M2) *
            (1 / (2 * lightConeMap M2 t)) = 1 / (2 * Real.sqrt (t ^ 2 + M2)) := by
          field_simp [hpos.ne', hsr_pos.ne']
        rw [hcancel]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · unfold lightConeDeriv
        have hprod : lightConeMap M2 t * (Real.sqrt (t ^ 2 + M2) - t) = M2 := by
          unfold lightConeMap
          have hsq : Real.sqrt (t ^ 2 + M2) ^ 2 = t ^ 2 + M2 := Real.sq_sqrt (by positivity)
          nlinarith
        have hdiff_le : Real.sqrt (t ^ 2 + M2) - t ≤ 2 * Real.sqrt (t ^ 2 + M2) := by
          have ht : -t ≤ Real.sqrt (t ^ 2 + M2) := by
            have h1 : |t| ≤ Real.sqrt (t ^ 2 + M2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
            linarith [neg_le_abs t]
          linarith
        have hval : lightConeMap M2 t / Real.sqrt (t ^ 2 + M2) *
            (1 / (2 * lightConeMap M2 t)) ^ 2 =
            (Real.sqrt (t ^ 2 + M2) - t) / (4 * Real.sqrt (t ^ 2 + M2) * M2) := by
          have hM2_ne : M2 ≠ 0 := hM2.ne'
          field_simp [hpos.ne', hsr_pos.ne', hM2_ne]
          linarith [hprod]
        rw [hval]
        calc (Real.sqrt (t ^ 2 + M2) - t) / (4 * Real.sqrt (t ^ 2 + M2) * M2)
            ≤ (2 * Real.sqrt (t ^ 2 + M2)) / (4 * Real.sqrt (t ^ 2 + M2) * M2) :=
              div_le_div_of_nonneg_right hdiff_le (by positivity)
          _ = 1 / (2 * M2) := by field_simp [hsr_pos.ne', hM2.ne']; ring
          _ ≤ 1 / (2 * m ^ 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
    gcongr
  have hS1 : Integrable (massShellRestrictionFn m hm f) volume := by
    have h := (massShellRestrictionSchwartz m hm f).integrable (μ := volume)
    have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
        massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
    simpa only [heq] using h
  have hS2 : MemLp (massShellRestrictionFn m hm f) 2 volume := by
    have h := (massShellRestrictionSchwartz m hm f).memLp 2 (by norm_num) volume
    have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
        massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
    simpa only [heq] using h
  constructor
  · refine ⟨hmH.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h1 := hlin 1 (Or.inl rfl)
    simp only [pow_one] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS1.2)
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have h2 := hlin 2 (Or.inr rfl)
    have hfinS : ∫⁻ p : Momentum, ‖massShellRestrictionFn m hm f p‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hlt : eLpNorm (massShellRestrictionFn m hm f) 2 volume < ⊤ :=
        (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mp hS2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (massShellRestrictionFn_continuous m hm f).aestronglyMeasurable] at hlt
      simp only [ENNReal.toReal_ofNat] at hlt
      by_contra htop
      push Not at htop
      rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have hfin : ∫⁻ k : Momentum, ‖lightConeWaveProfile m hm f k‖ₑ ^ (2 : ℝ) < ⊤ := by
      have hcast : ∀ (g : Momentum → ℂ),
          (∫⁻ p : Momentum, ‖g p‖ₑ ^ (2 : ℝ)) = ∫⁻ p : Momentum, ‖g p‖ₑ ^ (2 : ℕ) := fun g =>
        lintegral_congr fun p => ENNReal.rpow_natCast _ 2
      rw [hcast]
      rw [hcast] at hfinS
      exact h2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinS)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

private theorem continuous_fourierInv_of_integrable {H : Momentum → ℂ}
    (hH : Integrable H volume) :
    Continuous (FourierTransform.fourierInv H) := by
  have heq : FourierTransform.fourierInv H =
      VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ Momentum)) H := rfl
  rw [heq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner.neg) hH

private theorem memLp_fourierInv_of_integrable_memLp {H : Momentum → ℂ}
    (hH1 : Integrable H volume) (hH2 : MemLp H 2 volume) :
    MemLp (FourierTransform.fourierInv H) 2 volume := by
  let g : Lp ℂ 2 (volume : Measure Momentum) :=
    (Lp.fourierTransformₗᵢ Momentum ℂ).symm (hH2.toLp H)
  have hpair : ∀ φ : SchwartzMap Momentum ℂ,
      ∫ ξ : Momentum, φ ξ * (g ξ - FourierTransform.fourierInv H ξ) = 0 := by
    intro φ
    let φbar : SchwartzMap Momentum ℂ :=
      SchwartzMap.postcompCLM (Complex.conjCLE.toContinuousLinearMap) φ
    have hunit : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _ (φbar.toLp 2 volume) g =
        @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _
          ((FourierTransform.fourier φbar).toLp 2 volume) (hH2.toLp H) := by
      have h1 := (Lp.fourierTransformₗᵢ Momentum ℂ).inner_map_map (φbar.toLp 2 volume) g
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourier_eq φbar
    have hlhs : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _ (φbar.toLp 2 volume) g =
        ∫ ξ : Momentum, φ ξ * g ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [φbar.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_comm]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
    have hconj_F (k : Momentum) :
        (starRingEnd ℂ) (FourierTransform.fourier φbar k) =
          FourierTransform.fourierInv φ k := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq',
        Real.fourierInv_eq', ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
      congr 2
      push_cast
      ring
    have hrhs : @inner ℂ (Lp ℂ 2 (volume : Measure Momentum)) _
        ((FourierTransform.fourier φbar).toLp 2 volume) (hH2.toLp H) =
        ∫ ξ : Momentum, φ ξ * FourierTransform.fourierInv H ξ := by
      rw [L2.inner_def]
      have h1 : (∫ k : Momentum,
          @inner ℂ ℂ _ (((FourierTransform.fourier φbar).toLp 2 volume : Momentum → ℂ) k)
            ((hH2.toLp H : Momentum → ℂ) k)) =
          ∫ k : Momentum, FourierTransform.fourierInv φ k * H k := by
        refine integral_congr_ae ?_
        filter_upwards [(FourierTransform.fourier φbar).coeFn_toLp (p := 2) (by norm_num) volume,
          hH2.coeFn_toLp] with k hk1 hk2
        rw [hk1, hk2, RCLike.inner_apply, mul_comm, hconj_F k]
      rw [h1]
      have hfub : Integrable (fun p : Momentum × Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) * Complex.I) * φ p.2 * H p.1)
          (volume.prod volume) := by
        have hφ1 : Integrable (fun ξ : Momentum => φ ξ) volume := φ.integrable
        refine (hH1.norm.mul_prod hφ1.norm).mono' ?_ ?_
        · have hc : Continuous (fun p : Momentum × Momentum =>
              Complex.exp ((2 * Real.pi * inner ℝ p.2 p.1 : ℝ) * Complex.I) * φ p.2) :=
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_inner.comp
                (continuous_snd.prodMk continuous_fst)))).mul continuous_const)).mul
              (φ.continuous.comp continuous_snd)
          exact hc.aestronglyMeasurable.mul hH1.aestronglyMeasurable.comp_fst
        · filter_upwards with p
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
      calc ∫ k : Momentum, FourierTransform.fourierInv φ k * H k
          = ∫ k : Momentum, ∫ ξ : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ ξ k : ℝ) * Complex.I) * φ ξ * H k := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            dsimp only
            rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_mul_const]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            simp only [smul_eq_mul]
        _ = ∫ ξ : Momentum, ∫ k : Momentum,
              Complex.exp ((2 * Real.pi * inner ℝ ξ k : ℝ) * Complex.I) * φ ξ * H k :=
            integral_integral_swap hfub
        _ = ∫ ξ : Momentum, φ ξ * FourierTransform.fourierInv H ξ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only
            rw [Real.fourierInv_eq', ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            dsimp only
            rw [real_inner_comm ξ k, smul_eq_mul]
            ring
    have hint1 : Integrable (fun ξ : Momentum => φ ξ * g ξ) volume := by
      have h := L2.integrable_inner (𝕜 := ℂ) (φbar.toLp 2 volume) g
      refine h.congr ?_
      filter_upwards [φbar.coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
      rw [hξ, RCLike.inner_apply, mul_comm]
      have hcc : (starRingEnd ℂ) (φbar ξ) = φ ξ := star_star (φ ξ)
      rw [hcc]
    have hint2 : Integrable (fun ξ : Momentum => φ ξ * FourierTransform.fourierInv H ξ) volume := by
      have hcontF : Continuous (FourierTransform.fourierInv H) :=
        continuous_fourierInv_of_integrable hH1
      have hbdd : ∀ ξ : Momentum, ‖FourierTransform.fourierInv H ξ‖ ≤ ∫ k, ‖H k‖ := fun ξ => by
        rw [Real.fourierInv_eq']
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (φ.integrable.norm.mul_const (∫ k, ‖H k‖)).mono'
        (φ.continuous.aestronglyMeasurable.mul hcontF.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbdd ξ) (norm_nonneg _)
    have hsub : (fun ξ : Momentum => φ ξ * (g ξ - FourierTransform.fourierInv H ξ)) =
        fun ξ => φ ξ * g ξ - φ ξ * FourierTransform.fourierInv H ξ :=
      funext fun ξ => mul_sub _ _ _
    rw [hsub, integral_sub hint1 hint2, ← hlhs, ← hrhs, hunit, sub_self]
  let w : Momentum → ℂ := fun ξ => g ξ - FourierTransform.fourierInv H ξ
  have hw_loc : LocallyIntegrable w volume :=
    ((Lp.memLp g).locallyIntegrable (by norm_num)).sub
      (continuous_fourierInv_of_integrable hH1).locallyIntegrable
  let bumps : ℕ → ContDiffBump (0 : Momentum) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hn]
      linarith⟩
  have hconv_zero : ∀ n x₀,
      MeasureTheory.convolution ((bumps n).normed volume) w
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ = 0 := by
    intro n x₀
    let ψ : Momentum → ℂ := fun y => (((bumps n).normed volume (x₀ - y) : ℝ) : ℂ)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      Complex.ofRealCLM.contDiff.comp
        ((bumps n).contDiff_normed.comp (contDiff_const.sub contDiff_id))
    have hψ_comp : HasCompactSupport ψ := by
      have h1 : HasCompactSupport (fun y : Momentum => (bumps n).normed volume (x₀ - y)) := by
        have hc := (bumps n).hasCompactSupport_normed (μ := volume)
        let hhomeo : Momentum ≃ₜ Momentum :=
          (Homeomorph.neg Momentum).trans (Homeomorph.addLeft x₀)
        have heq : (fun y : Momentum => (bumps n).normed volume (x₀ - y)) =
            ((bumps n).normed volume) ∘ hhomeo := by
          ext y
          simp [hhomeo, sub_eq_add_neg]
        rw [heq]
        exact hc.comp_homeomorph hhomeo
      exact h1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    let φ : SchwartzMap Momentum ℂ := hψ_comp.toSchwartzMap hψ_smooth
    have hconv_eq : MeasureTheory.convolution ((bumps n).normed volume) w
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ =
        ∫ y : Momentum, φ y * w y := by
      rw [convolution_eq_swap]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, φ, HasCompactSupport.toSchwartzMap_toFun, ψ,
        Complex.real_smul]
    rw [hconv_eq]
    exact hpair φ
  have hae_tendsto := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bumps) (l := atTop) (K := 2)
    (by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [bumps, one_div] using h1)
    (Filter.Eventually.of_forall fun n => by
      simp only [bumps]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hn.ne']
      linarith)
    hw_loc
  have hae_eq : (⇑g : Momentum → ℂ) =ᵐ[volume] FourierTransform.fourierInv H := by
    filter_upwards [hae_tendsto] with x₀ hx₀
    simp_rw [hconv_zero] at hx₀
    exact sub_eq_zero.mp (tendsto_nhds_unique hx₀ tendsto_const_nhds)
  exact (Lp.memLp g).ae_eq hae_eq

private theorem classicalWaveFourier_stdEdge_eq_fourierInv (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (s : ℝ) (y : Fin 2 → ℝ) :
    ClassicalWaveModularEnergy.classicalWaveFourier m hm f
        (LinearizedAreaIdentity.stdEdgeParam s y) =
      FourierTransform.fourierInv (lightConeWaveProfile m hm f) (WithLp.toLp 2 ![s, y 0, y 1]) := by
  have hphase_std (p : Momentum) :
      2 * Real.pi * inner ℝ (WithLp.toLp 2 (LinearizedAreaIdentity.stdEdgeParam s y))
        (massShellEmbed m hm p) =
        2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
      LinearizedAreaIdentity.stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    change 2 * Real.pi * (onShellEnergy m hm p * s + p 0 * s + p 1 * y 0 + p 2 * y 1) = _
    ring
  have hdens : Integrable (fun p : Momentum =>
      (1 / (2 * onShellEnergy m hm p) : ℝ) •
        (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
          Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p))) volume := by
    have hS1 : Integrable (massShellRestrictionFn m hm f) volume := by
      have h := (massShellRestrictionSchwartz m hm f).integrable (μ := volume)
      have heq : (⇑(massShellRestrictionSchwartz m hm f) : Momentum → ℂ) =
          massShellRestrictionFn m hm f := funext (massShellRestrictionSchwartz_eq m hm f)
      simpa only [heq] using h
    have hc : Continuous (fun p : Momentum =>
        (1 / (2 * onShellEnergy m hm p) : ℝ) •
          (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
            Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p))) := by
      have hω := (onShellEnergy_contDiff m hm).continuous
      have h0 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have h1 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have h2 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      refine (continuous_const.div (continuous_const.mul hω)
        fun p => mul_ne_zero two_ne_zero (onShellEnergy_pos m hm p).ne').smul ?_
      refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)).mul
        (Complex.continuous_conj.comp (massShellRestrictionFn_continuous m hm f))
      exact continuous_const.mul (((continuous_const.mul (hω.add h0)).add
        (continuous_const.mul h1)).add (continuous_const.mul h2))
    refine (hS1.norm.const_mul (1 / (2 * m))).mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm p), norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (massShellDensity_le m hm p) (norm_nonneg _)
  have hlhs : ClassicalWaveModularEnergy.classicalWaveFourier m hm f
        (LinearizedAreaIdentity.stdEdgeParam s y) =
      ∫ p : Momentum,
        (1 / (2 * onShellEnergy m hm p) : ℝ) •
          (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm p + p 0) + y 0 * p 1 + y 1 * p 2) : ℝ) *
            Complex.I) * (starRingEnd ℂ) (massShellRestrictionFn m hm f p)) := by
    unfold ClassicalWaveModularEnergy.classicalWaveFourier massShellMeasure
    have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
      Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
        (onShellEnergy_contDiff m hm).continuous.measurable))
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, hphase_std p]
  rw [hlhs, Real.fourierInv_eq']
  have hH_int := (lightConeWaveProfile_integrable_and_memLp m hm f).1
  have hinner_k (k : Momentum) :
      inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) = s * k 0 + y 0 * k 1 + y 1 * k 2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hrhs_int : Integrable (fun k : Momentum =>
      Complex.exp ((2 * Real.pi * inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeWaveProfile m hm f k) volume := by
    refine hH_int.norm.mono' ?_ ?_
    · have hc : Continuous (fun k : Momentum =>
          Complex.exp ((2 * Real.pi * inner ℝ k (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_inner.comp
            (continuous_id.prodMk continuous_const)))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul hH_int.aestronglyMeasurable
    · filter_upwards with k
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit := measurePreserving_momentumSplitEquiv
  rw [← hsplit.symm.integral_comp momentumSplitEquiv.symm.measurableEmbedding,
    ← hsplit.symm.integral_comp momentumSplitEquiv.symm.measurableEmbedding]
  rw [integral_prod_symm (fun x : ℝ × (Fin 2 → ℝ) =>
        (1 / (2 * onShellEnergy m hm (momentumSplitEquiv.symm x)) : ℝ) •
          (Complex.exp ((2 * Real.pi * (s * (onShellEnergy m hm (momentumSplitEquiv.symm x) +
            (momentumSplitEquiv.symm x) 0) + y 0 * (momentumSplitEquiv.symm x) 1 +
            y 1 * (momentumSplitEquiv.symm x) 2) : ℝ) * Complex.I) *
            (starRingEnd ℂ) (massShellRestrictionFn m hm f (momentumSplitEquiv.symm x))))
      ((hsplit.symm.integrable_comp_emb momentumSplitEquiv.symm.measurableEmbedding).mpr hdens),
    integral_prod_symm (fun x : ℝ × (Fin 2 → ℝ) =>
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm x)
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeWaveProfile m hm f (momentumSplitEquiv.symm x))
      ((hsplit.symm.integrable_comp_emb momentumSplitEquiv.symm.measurableEmbedding).mpr hrhs_int)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun pperp => ?_)
  dsimp only
  let M2 : ℝ := pperp 0 ^ 2 + pperp 1 ^ 2 + m ^ 2
  have hM2 : 0 < M2 := by positivity
  have hset_zero : ∫ w in (Ioi (0 : ℝ))ᶜ,
      Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
        (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    have hwnot : ¬ (0 < w) := hw
    rw [momentumSplitEquiv_symm_apply]
    simp [lightConeWaveProfile, hwnot]
  have hcompl : ∫ w : ℝ,
      Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
        (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
        lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp)) =
      ∫ w in Ioi (0 : ℝ),
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp)) := by
    by_cases hint_w : Integrable (fun w : ℝ =>
        Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
          (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
          lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))) volume
    · rw [← integral_add_compl measurableSet_Ioi hint_w, hset_zero, add_zero]
    · have hint_Ioi : ¬ IntegrableOn (fun w : ℝ =>
          Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
            (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
            lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))) (Ioi (0 : ℝ)) volume := by
        intro hIoi
        apply hint_w
        have hIc : IntegrableOn (fun w : ℝ =>
            Complex.exp ((2 * Real.pi * inner ℝ (momentumSplitEquiv.symm (w, pperp))
              (WithLp.toLp 2 ![s, y 0, y 1]) : ℝ) * Complex.I) •
              lightConeWaveProfile m hm f (momentumSplitEquiv.symm (w, pperp))) (Ioi (0 : ℝ))ᶜ volume := by
          refine (integrableOn_zero (μ := volume) (s := (Ioi (0 : ℝ))ᶜ)).congr_fun
            (fun w hw => ?_) measurableSet_Ioi.compl
          have hwnot : ¬ (0 < w) := hw
          rw [momentumSplitEquiv_symm_apply]
          simp [lightConeWaveProfile, hwnot]
        simpa [Set.union_compl_self] using hIoi.union hIc
      rw [integral_undef hint_w, integral_undef hint_Ioi]
  rw [hcompl, ← lightConeMap_range hM2,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (lightConeMap_hasDerivAt hM2 t).hasDerivWithinAt)
      (lightConeMap_strictMono hM2).injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hω_eq : onShellEnergy m hm (momentumSplitEquiv.symm (t, pperp)) = Real.sqrt (t ^ 2 + M2) := by
    rw [momentumSplitEquiv_symm_apply]
    unfold onShellEnergy
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, M2]
    ring
  have hpos := lightConeMap_pos hM2 t
  have hsr_pos : 0 < Real.sqrt (t ^ 2 + M2) := Real.sqrt_pos.mpr (by positivity)
  have hder_pos : 0 < lightConeDeriv M2 t := div_pos hpos hsr_pos
  have hinv := lightConeMap_inv_eq hM2 t
  unfold lightConeInv at hinv
  rw [abs_of_pos hder_pos, hinner_k, hω_eq]
  simp only [momentumSplitEquiv_symm_apply, lightConeDeriv, lightConeMap, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold lightConeWaveProfile
  change _ = ((Real.sqrt (t ^ 2 + M2) + t) / Real.sqrt (t ^ 2 + M2)) •
    (Complex.exp ((2 * Real.pi * (s * (Real.sqrt (t ^ 2 + M2) + t) + y 0 * pperp 0 + y 1 * pperp 1) : ℝ) *
      Complex.I) •
      (if 0 < lightConeMap M2 t then
        ((1 / (2 * lightConeMap M2 t) : ℝ) : ℂ) *
          (starRingEnd ℂ) (massShellRestrictionFn m hm f
            (WithLp.toLp 2 ![(lightConeMap M2 t ^ 2 - M2) / (2 * lightConeMap M2 t),
              pperp 0, pperp 1]))
      else 0))
  simp only [hpos, ↓reduceIte]
  rw [hinv, smul_eq_mul, Complex.real_smul, Complex.real_smul]
  have hposC : ((Real.sqrt (t ^ 2 + M2) + t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsrC : (Real.sqrt (t ^ 2 + M2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsr_pos.ne'
  unfold lightConeMap
  push_cast at hposC ⊢
  field_simp [hposC, hsrC]

private theorem classicalWave_stdEdge_memLp_two (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    MemLp (fun z : ℝ × (Fin 2 → ℝ) =>
      ClassicalWaveModularEnergy.classicalWave m hm f
        (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) 2 volume := by
  obtain ⟨hH1, hH2⟩ := lightConeWaveProfile_integrable_and_memLp m hm f
  have hF2 : MemLp (FourierTransform.fourierInv (lightConeWaveProfile m hm f)) 2 volume :=
    memLp_fourierInv_of_integrable_memLp hH1 hH2
  have hsplit := measurePreserving_momentumSplitEquiv
  have hpull : MemLp (fun z : ℝ × (Fin 2 → ℝ) =>
      FourierTransform.fourierInv (lightConeWaveProfile m hm f) (momentumSplitEquiv.symm z)) 2 volume :=
    hF2.comp_measurePreserving hsplit.symm
  have him : MemLp (fun z : ℝ × (Fin 2 → ℝ) =>
      (FourierTransform.fourierInv (lightConeWaveProfile m hm f)
        (momentumSplitEquiv.symm z)).im) 2 volume :=
    hpull.norm.mono' (Complex.continuous_im.comp_aestronglyMeasurable hpull.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm _)
  have hcomp := (him.const_mul 2).const_mul ClassicalWaveModularEnergy.canonicalWaveScale
  refine hcomp.ae_eq (Filter.Eventually.of_forall fun z => ?_)
  unfold ClassicalWaveModularEnergy.classicalWave
  rw [momentumSplitEquiv_symm_apply, ← classicalWaveFourier_stdEdge_eq_fourierInv]

private theorem classicalWave_poincareEdge_decay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
      |ClassicalWaveModularEnergy.classicalWave m hm f
        (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ k := by
  let f' := poincareActTestFn g⁻¹ f
  obtain ⟨C, hC_nn, hC⟩ :=
    ClassicalWaveModularEnergy.classicalWave_locallyUniform_spatialDecay m hm f' |s| k
  refine ⟨C, hC_nn, fun y => ?_⟩
  have hcov := ClassicalWaveModularEnergy.classicalWave_poincareActTestFn_inv m hm g f
    (LinearizedAreaIdentity.stdEdgeParam s y)
  have hpt : LinearizedAreaIdentity.poincareEdgeParam g s y =
      (sl2c_to_lorentz g.2).val *ᵥ LinearizedAreaIdentity.stdEdgeParam s y + g.1 := rfl
  rw [hpt, ← hcov]
  let xm : Momentum := WithLp.toLp 2 ![s, y 0, y 1]
  have hstd : LinearizedAreaIdentity.stdEdgeParam s y =
      ClassicalWaveModularEnergy.spacetimePoint s xm := by
    ext i; fin_cases i <;> rfl
  rw [hstd, le_div_iff₀ (by positivity)]
  have hy_le : ‖y‖ ≤ ‖xm‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg xm)]
    intro i
    fin_cases i
    · simpa [xm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := (2 : ENNReal)) xm (1 : Fin 3)
    · simpa [xm, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := (2 : ENNReal)) xm (2 : Fin 3)
  have hpow : (1 + ‖y‖) ^ k ≤ (1 + ‖xm‖) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  have hstep : |ClassicalWaveModularEnergy.classicalWave m hm f'
        (ClassicalWaveModularEnergy.spacetimePoint s xm)| * (1 + ‖y‖) ^ k ≤
      (1 + ‖xm‖) ^ k * |ClassicalWaveModularEnergy.classicalWave m hm f'
        (ClassicalWaveModularEnergy.spacetimePoint s xm)| := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  exact hstep.trans (hC s le_rfl xm)

private theorem integrable_inv_one_add_norm_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private theorem classicalWave_poincareEdge_sq_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    Integrable (fun y : Fin 2 → ℝ =>
      (ClassicalWaveModularEnergy.classicalWave m hm f
        (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := classicalWave_poincareEdge_decay m hm f g s 2
  have hcont : Continuous (fun y : Fin 2 → ℝ =>
      (ClassicalWaveModularEnergy.classicalWave m hm f
        (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2) := by
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    have hpe : Continuous (LinearizedAreaIdentity.poincareEdgeParam g s) :=
      ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    exact ((ClassicalWaveModularEnergy.contDiff_classicalWave m hm f).continuous.comp hpe).pow 2
  refine (integrable_inv_one_add_norm_cube_fin2.const_mul (C ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : (ClassicalWaveModularEnergy.classicalWave m hm f
      (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2 ≤ (C / (1 + ‖y‖) ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
  have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hpow : (1 + ‖y‖) ^ 3 ≤ (1 + ‖y‖) ^ 4 := by nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖y‖) 3]
  calc (ClassicalWaveModularEnergy.classicalWave m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2
      ≤ (C / (1 + ‖y‖) ^ 2) ^ 2 := h1
    _ = C ^ 2 / (1 + ‖y‖) ^ 4 := by rw [div_pow, ← pow_mul]
    _ ≤ C ^ 2 / (1 + ‖y‖) ^ 3 := div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) hpow
    _ = C ^ 2 * (1 / (1 + ‖y‖) ^ 3) := by ring

private theorem classicalWave_poincareEdge_deriv_deriv_sq_integrable (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ =>
        (ClassicalWaveModularEnergy.classicalWave m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s) := by
  let φ := ClassicalWaveModularEnergy.classicalWave m hm f
  have hφ : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hheq : (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s) =
      fun y => ∑ a : Fin 4, ∑ b : Fin 4,
        LinearizedAreaIdentity.poincareNullDir g a * LinearizedAreaIdentity.poincareNullDir g b *
          (2 * pd a φ (LinearizedAreaIdentity.poincareEdgeParam g s y) *
              pd b φ (LinearizedAreaIdentity.poincareEdgeParam g s y) +
            2 * φ (LinearizedAreaIdentity.poincareEdgeParam g s y) *
              pd a (pd b φ) (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
    funext y
    rw [deriv_deriv_poincareEdge (hφ.pow 2) g y s]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hpd1 : pd b (fun z => (φ z) ^ 2) = fun z => 2 * φ z * pd b φ z := by
      ext z
      have hsq : (fun w => (φ w) ^ 2) = fun w => φ w * φ w := funext fun w => sq (φ w)
      rw [hsq, pd_mul (hφ.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
      ring
    rw [hpd1]
    have hdφ : DifferentiableAt ℝ φ (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      hφ.differentiable (by simp) _
    have hdpb : DifferentiableAt ℝ (pd b φ) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hφ.contDiffOn b) (mem_univ _)
    have h2φ : pd a (fun z => 2 * φ z * pd b φ z)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        pd a (fun z => 2 * φ z) (LinearizedAreaIdentity.poincareEdgeParam g s y) *
          pd b φ (LinearizedAreaIdentity.poincareEdgeParam g s y) +
        (2 * φ (LinearizedAreaIdentity.poincareEdgeParam g s y)) *
          pd a (pd b φ) (LinearizedAreaIdentity.poincareEdgeParam g s y) :=
      pd_mul (hdφ.const_mul 2) hdpb a
    rw [h2φ, pd_const_mul 2 hdφ]
  rw [hheq]
  have hint_prod : ∀ f₁ f₂ : SchwartzSpace4,
      Integrable (fun y : Fin 2 → ℝ =>
        ClassicalWaveModularEnergy.classicalWave m hm f₁
          (LinearizedAreaIdentity.poincareEdgeParam g s y) *
        ClassicalWaveModularEnergy.classicalWave m hm f₂
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) := fun f₁ f₂ => by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := classicalWave_poincareEdge_decay m hm f₁ g s 2
    obtain ⟨C₂, hC₂_nn, hC₂⟩ := classicalWave_poincareEdge_decay m hm f₂ g s 2
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    have hpe : Continuous (LinearizedAreaIdentity.poincareEdgeParam g s) :=
      ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        ClassicalWaveModularEnergy.classicalWave m hm f₁
          (LinearizedAreaIdentity.poincareEdgeParam g s y) *
        ClassicalWaveModularEnergy.classicalWave m hm f₂
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) :=
      ((ClassicalWaveModularEnergy.contDiff_classicalWave m hm f₁).continuous.comp hpe).mul
        ((ClassicalWaveModularEnergy.contDiff_classicalWave m hm f₂).continuous.comp hpe)
    refine (integrable_inv_one_add_norm_cube_fin2.const_mul (C₁ * C₂)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hpow : (1 + ‖y‖) ^ 3 ≤ (1 + ‖y‖) ^ 4 := by
      nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖y‖) 3]
    calc |ClassicalWaveModularEnergy.classicalWave m hm f₁
            (LinearizedAreaIdentity.poincareEdgeParam g s y)| *
          |ClassicalWaveModularEnergy.classicalWave m hm f₂
            (LinearizedAreaIdentity.poincareEdgeParam g s y)|
        ≤ (C₁ / (1 + ‖y‖) ^ 2) * (C₂ / (1 + ‖y‖) ^ 2) :=
          mul_le_mul (hC₁ y) (hC₂ y) (abs_nonneg _) (by positivity)
      _ = (C₁ * C₂) / (1 + ‖y‖) ^ 4 := by rw [div_mul_div_comm, ← pow_add]
      _ ≤ (C₁ * C₂) / (1 + ‖y‖) ^ 3 :=
          div_le_div_of_nonneg_left (mul_nonneg hC₁_nn hC₂_nn) (by positivity) hpow
      _ = C₁ * C₂ * (1 / (1 + ‖y‖) ^ 3) := by ring
  refine integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => ?_
  have hpda : pd a φ = ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a f) :=
    funext (ClassicalWaveModularEnergy.pd_classicalWave m hm a f)
  have hpdb : pd b φ = ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv b f) :=
    funext (ClassicalWaveModularEnergy.pd_classicalWave m hm b f)
  have hpdab : pd a (pd b φ) =
      ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a (coordinateDeriv b f)) := by
    rw [hpdb]
    exact funext (ClassicalWaveModularEnergy.pd_classicalWave m hm a (coordinateDeriv b f))
  rw [hpdab, hpda, hpdb]
  have ht1 : Integrable (fun y : Fin 2 → ℝ =>
      2 * ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a f)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) *
        ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv b f)
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
    simpa only [mul_assoc] using (hint_prod (coordinateDeriv a f) (coordinateDeriv b f)).const_mul 2
  have ht2 : Integrable (fun y : Fin 2 → ℝ =>
      2 * ClassicalWaveModularEnergy.classicalWave m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g s y) *
        ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a (coordinateDeriv b f))
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
    simpa only [mul_assoc] using
      (hint_prod f (coordinateDeriv a (coordinateDeriv b f))).const_mul 2
  exact (ht1.add ht2).const_mul _

private def massAdaptedCutBump (m : ℝ) (hm : 0 < m) : ContDiffBump (0 : ℝ) :=
  let r : ℝ := min (1 / 8) (1 / (8 * m))
  ⟨r / 2, r, by positivity, by
    have hr : 0 < r := lt_min (by norm_num) (by positivity)
    linarith⟩

private def massAdaptedCutFun (m : ℝ) (hm : 0 < m) (x : Position) : ℝ :=
  massAdaptedCutBump m hm (x 0) * massAdaptedCutBump m hm (x 1) *
    massAdaptedCutBump m hm (x 2) * massAdaptedCutBump m hm (x 3)

private theorem massAdaptedCutFun_smooth (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ∞ (massAdaptedCutFun m hm) := by
  let b := massAdaptedCutBump m hm
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Position => b (x i)) := fun i =>
    b.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)

private theorem massAdaptedCutFun_hasCompactSupport (m : ℝ) (hm : 0 < m) :
    HasCompactSupport (massAdaptedCutFun m hm) := by
  let b := massAdaptedCutBump m hm
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Position) 1) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin 4, |x i| < 1 / 8 := fun i => by
    have hbi : massAdaptedCutBump m hm (x i) ≠ 0 := by
      intro hz
      apply hx
      match i with
      | 0 => simp [massAdaptedCutFun, hz]
      | 1 => simp [massAdaptedCutFun, hz]
      | 2 => simp [massAdaptedCutFun, hz]
      | 3 => simp [massAdaptedCutFun, hz]
    have hmem : x i ∈ Function.support b := hbi
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans_le (min_le_left _ _)
  have hsq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    have hs : ∀ i : Fin 4, x i ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := fun i => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i).le 2
    nlinarith [hs 0, hs 1, hs 2, hs 3]
  exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq

private def massAdaptedCutTestFn (m : ℝ) (hm : 0 < m) : SchwartzSpace4 :=
  (massAdaptedCutFun_hasCompactSupport m hm).toSchwartzMap (massAdaptedCutFun_smooth m hm)

private theorem massAdaptedCutTestFn_zero (m : ℝ) (hm : 0 < m) :
    massAdaptedCutTestFn m hm 0 = 1 := by
  have hb0 : massAdaptedCutBump m hm 0 = 1 :=
    (massAdaptedCutBump m hm).one_of_mem_closedBall
      (by simp [Metric.mem_closedBall, (massAdaptedCutBump m hm).rIn_pos.le])
  change massAdaptedCutFun m hm 0 = 1
  simp [massAdaptedCutFun, hb0]

private theorem massAdaptedCutTestFn_re_pos (m : ℝ) (hm : 0 < m) :
    0 < (massShellRestrictionFn m hm (massAdaptedCutTestFn m hm) 0).re := by
  let f := massAdaptedCutTestFn m hm
  let b := massAdaptedCutBump m hm
  have hre_eq : (massShellRestrictionFn m hm f 0).re =
      ∫ x : Position, Real.cos (2 * Real.pi * m * x 0) * f x := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hint : Integrable (fun x : Position =>
        Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm 0) : ℝ) * Complex.I) *
          (f x : ℂ)) :=
      (toComplexSchwartz f).integrable.bdd_mul
        (by
          have hc : Continuous (fun x : Position =>
              Complex.exp ((2 * Real.pi * inner ℝ x (massShellEmbed m hm 0) : ℝ) * Complex.I)) :=
            Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
          exact hc.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ => by
          simpa only [Complex.norm_exp_ofReal_mul_I] using (le_refl (1 : ℝ)))
    have hcomm := (Complex.reCLM.integral_comp_comm hint).symm
    refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    have hinner : inner ℝ x (massShellEmbed m hm 0) = m * x 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_four, massShellEmbed, WithLp.equiv_symm_apply,
        WithLp.equiv_apply, onShellEnergy_zero, PiLp.zero_apply, RCLike.inner_apply,
        conj_trivial, zero_mul, add_zero]
    rw [hinner]
    change (Complex.exp (((2 * Real.pi * (m * x 0) : ℝ) : ℂ) * Complex.I) * (f x : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring_nf
  rw [hre_eq]
  have hcont : Continuous (fun x : Position => Real.cos (2 * Real.pi * m * x 0) * f x) :=
    (Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul f.continuous
  have hint : Integrable (fun x : Position => Real.cos (2 * Real.pi * m * x 0) * f x) :=
    f.integrable.bdd_mul
      (Real.continuous_cos.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * Real.pi * m * x 0))
  have hnn : ∀ x : Position, 0 ≤ Real.cos (2 * Real.pi * m * x 0) * f x := fun x => by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hbi : b (x 0) ≠ 0 := by
        intro hz
        apply hx
        change b (x 0) * b (x 1) * b (x 2) * b (x 3) = 0
        rw [hz]; ring
      have hmem : x 0 ∈ Function.support b := hbi
      rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      have hr : |x 0| < 1 / (8 * m) := hmem.trans_le (min_le_right _ _)
      have hmx : |m * x 0| < 1 / 8 := by
        rw [abs_mul, abs_of_pos hm]
        have h1 := mul_lt_mul_of_pos_left hr hm
        have h2 : m * (1 / (8 * m)) = 1 / 8 := by field_simp [hm.ne']
        linarith
      have hcos : 0 ≤ Real.cos (2 * Real.pi * m * x 0) := by
        apply Real.cos_nonneg_of_mem_Icc
        have hb := abs_lt.mp hmx
        constructor <;> nlinarith [Real.pi_pos]
      have hfnn : 0 ≤ f x := by
        change 0 ≤ b (x 0) * b (x 1) * b (x 2) * b (x 3)
        exact mul_nonneg (mul_nonneg (mul_nonneg (b.nonneg' _) (b.nonneg' _)) (b.nonneg' _))
          (b.nonneg' _)
      exact mul_nonneg hcos hfnn
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Position))
    hcont hint hnn (by simp [f, massAdaptedCutTestFn_zero])

private theorem massAdaptedCutTestFn_restriction_real_and_even (m : ℝ) (hm : 0 < m)
    (p : Momentum) :
    (starRingEnd ℂ) (massShellRestrictionFn m hm (massAdaptedCutTestFn m hm) p) =
      massShellRestrictionFn m hm (massAdaptedCutTestFn m hm) p ∧
    massShellRestrictionFn m hm (massAdaptedCutTestFn m hm) (-p) =
      massShellRestrictionFn m hm (massAdaptedCutTestFn m hm) p := by
  let f := massAdaptedCutTestFn m hm
  let b := massAdaptedCutBump m hm
  have hfeven : ∀ x : Position, f (-x) = f x := fun x => by
    change b ((-x) 0) * b ((-x) 1) * b ((-x) 2) * b ((-x) 3) =
      b (x 0) * b (x 1) * b (x 2) * b (x 3)
    simp only [PiLp.neg_apply, b.neg]
  have hreal : (starRingEnd ℂ) (massShellRestrictionFn m hm f p) =
      massShellRestrictionFn m hm f p := by
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_conj]
    rw [← integral_neg_eq_self _ (volume : Measure Position)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [smul_eq_mul]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    have hfx : f (-x) = f x := hfeven x
    change Complex.exp (((2 * Real.pi * -inner ℝ x (massShellEmbed m hm p) : ℝ) : ℂ) * (-Complex.I)) *
        (starRingEnd ℂ) (f (-x) : ℂ) = _
    rw [Complex.conj_ofReal, hfx]
    congr 2
    push_cast
    ring
  have heven : massShellRestrictionFn m hm f (-p) = massShellRestrictionFn m hm f p := by
    let R : Position ≃ₗᵢ[ℝ] Position :=
      { toFun := fun x => WithLp.toLp 2 ![x 0, -(x 1), -(x 2), -(x 3)]
        invFun := fun x => WithLp.toLp 2 ![x 0, -(x 1), -(x 2), -(x 3)]
        map_add' := fun u v => by
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r u => by
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
        left_inv := fun u => by
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
        right_inv := fun u => by
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp
        norm_map' := fun u => by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
            PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
          simp [Real.norm_eq_abs, sq_abs] }
    have hmp : MeasurePreserving R volume volume := R.measurePreserving
    unfold massShellRestrictionFn
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq',
      ← hmp.integral_comp R.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [smul_eq_mul]
    have hRx : f (R x) = f x := by
      change b (x 0) * b (-(x 1)) * b (-(x 2)) * b (-(x 3)) =
        b (x 0) * b (x 1) * b (x 2) * b (x 3)
      simp only [b.neg]
    have hinner : inner ℝ (R x) (massShellEmbed m hm (-p)) =
        inner ℝ x (massShellEmbed m hm p) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
        simp [onShellEnergy, norm_neg]
      simp only [RCLike.inner_apply, conj_trivial, R, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        massShellEmbed, WithLp.equiv_symm_apply, WithLp.equiv_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.neg_apply, hω]
      ring
    change Complex.exp ((2 * Real.pi * inner ℝ (R x) (massShellEmbed m hm (-p)) : ℝ) * Complex.I) *
        (f (R x) : ℂ) = _
    rw [hinner, hRx]
    rfl
  exact ⟨hreal, heven⟩

private theorem massAdaptedCutTestFn_wave_zero_at_t0 (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (hx0 : x 0 = 0) :
    ClassicalWaveModularEnergy.classicalWave m hm (massAdaptedCutTestFn m hm) x = 0 := by
  let f := massAdaptedCutTestFn m hm
  have hconj : (starRingEnd ℂ) (ClassicalWaveModularEnergy.classicalWaveFourier m hm f x) =
      ClassicalWaveModularEnergy.classicalWaveFourier m hm f x := by
    unfold ClassicalWaveModularEnergy.classicalWaveFourier massShellMeasure
    have hρ_meas : Measurable (fun p : Momentum => ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
      Measurable.ennreal_ofReal (measurable_const.div (measurable_const.mul
        (onShellEnergy_contDiff m hm).continuous.measurable))
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← integral_conj, ← integral_neg_eq_self _ (volume : Measure Momentum)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
      simp [onShellEnergy, norm_neg]
    have hre := massAdaptedCutTestFn_restriction_real_and_even m hm p
    have hinner : inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm (-p)) =
        -inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, massShellEmbed,
        WithLp.equiv_symm_apply, WithLp.equiv_apply, PiLp.neg_apply, hx0, hω]
      ring
    rw [hω, ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, Complex.real_smul,
      Complex.real_smul, map_mul, Complex.conj_ofReal, map_mul, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, hinner, hre.2, hre.1, hre.1]
    congr 2
    push_cast
    ring
  have him : (ClassicalWaveModularEnergy.classicalWaveFourier m hm f x).im = 0 := by
    have h1 := congrArg Complex.im hconj
    rw [Complex.conj_im] at h1
    linarith
  unfold ClassicalWaveModularEnergy.classicalWave
  rw [him]
  ring

private theorem exists_edge_cutting_t0_wave (m : ℝ) (hm : 0 < m) :
    let f := massAdaptedCutTestFn m hm
    let φ := ClassicalWaveModularEnergy.classicalWave m hm f
    f ≠ 0 ∧ f 0 ≠ 0 ∧
    ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
    ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
    ∃ g₀ : PoincareCover,
      LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0 0 = 0 ∧
      (∀ y : Fin 2 → ℝ,
        deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)) ^ 2)) 0 =
          2 * (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y)) ^ 2) ∧
      pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0) ≠ 0 ∧
      0 < ∫ y : Fin 2 → ℝ,
        deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)) ^ 2)) 0 ∧
      0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g₀)) 0 ∧
      quad (improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0))
        (LinearizedAreaIdentity.poincareNullDir g₀)
        (LinearizedAreaIdentity.poincareNullDir g₀) < 0 := by
  intro f φ
  have hf0 : f 0 ≠ 0 := by rw [massAdaptedCutTestFn_zero m hm]; exact one_ne_zero
  have hfne : f ≠ 0 := fun h0 => hf0 (by rw [h0]; rfl)
  have hnotR : ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : Position) ∈ rightRindlerWedge := hsub hf0
    change |(0 : ℝ)| < 0 at h0; simp at h0
  have hnotL : ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) := by
    intro hsub
    have h0 : WithLp.ofLp (0 : Position) ∈ leftRindlerWedge := hsub hf0
    change |(0 : ℝ)| < -0 at h0; simp at h0
  have hfn_ne : massShellRestrictionFn m hm f ≠ 0 := fun h0 => by
    have hpos := massAdaptedCutTestFn_re_pos m hm
    have hzero := congrFun h0 0
    rw [hzero, Pi.zero_apply, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hex_pd0 : ∃ xsp : Momentum, pd 0 φ (ClassicalWaveModularEnergy.spacetimePoint 0 xsp) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hφ_all : ∀ x : MinkowskiSpace, φ x = 0 := by
      intro x
      let xm : Momentum := WithLp.toLp 2 ![x 1, x 2, x 3]
      have hx_eq : x = ClassicalWaveModularEnergy.spacetimePoint (x 0) xm := by
        ext i; fin_cases i <;> rfl
      rw [hx_eq]
      dsimp only [φ]
      rw [ClassicalWaveModularEnergy.classicalWave_eq_generalClassicalSolution]
      have hslice0 : ClassicalWaveModularEnergy.classicalWaveSlice m hm f 0 = 0 := by
        ext y
        rw [ClassicalWaveModularEnergy.classicalWaveSlice_apply]
        exact massAdaptedCutTestFn_wave_zero_at_t0 m hm _ rfl
      have htslice0 : ClassicalWaveModularEnergy.classicalWaveTimeDerivSlice m hm f 0 = 0 := by
        ext y
        rw [ClassicalWaveModularEnergy.classicalWaveTimeDerivSlice_apply]
        exact hall y
      rw [hslice0, htslice0]
      unfold ClassicalWaveModularEnergy.generalClassicalSolution
      have hcs0 : ∀ τ : ℝ, PauliJordan.classicalSolution m hm 0 τ xm = 0 := fun τ => by
        unfold PauliJordan.classicalSolution PauliJordan.classicalFourier
        have hamp : PauliJordan.classicalAmplitude (0 : PauliJordan.SpatialSchwartz) = fun _ => 0 := by
          funext q
          unfold PauliJordan.classicalAmplitude PauliJordan.spatialInverseFourier
          simp
        rw [hamp]
        simp [VectorFourier.fourierIntegral]
      have hd0 : deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm 0 τ xm) (x 0) = 0 := by
        rw [show (fun τ : ℝ => PauliJordan.classicalSolution m hm 0 τ xm) = fun _ => 0 from
          funext hcs0, deriv_const]
      rw [hd0, hcs0, add_zero, mul_zero]
    obtain ⟨⟨x, hx⟩, _, _, _⟩ :=
      LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m hm 1 one_pos f hfn_ne
    rw [classicalWave_existence_eq] at hx
    exact hx (hφ_all x)
  obtain ⟨xsp, hxsp⟩ := hex_pd0
  let g₀ : PoincareCover := (![0, xsp 0, xsp 1, xsp 2], 1)
  have hpe_t0 : ∀ y : Fin 2 → ℝ, LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y 0 = 0 := fun y => by
    simp [LinearizedAreaIdentity.poincareEdgeParam, LinearizedAreaIdentity.stdEdgeParam,
      lorentzAction, g₀, map_one, RestrictedLorentzGroup.one_val]
  have hpe_00 : LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0 =
      ClassicalWaveModularEnergy.spacetimePoint 0 xsp := by
    ext i
    fin_cases i <;>
      simp [LinearizedAreaIdentity.poincareEdgeParam, LinearizedAreaIdentity.stdEdgeParam,
        lorentzAction, g₀, map_one, RestrictedLorentzGroup.one_val,
        ClassicalWaveModularEnergy.spacetimePoint]
  have hdir_g₀ : LinearizedAreaIdentity.poincareNullDir g₀ = LinearizedAreaIdentity.stdNullVec := by
    simp [LinearizedAreaIdentity.poincareNullDir, lorentzAction, g₀, map_one,
      RestrictedLorentzGroup.one_val]
  have hφ_cd : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hpd1_zero : ∀ y : Fin 2 → ℝ,
      pd 1 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y) = 0 := fun y => by
    let p := LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y
    have hline : HasDerivAt (fun t : ℝ => p + t • Pi.single (1 : Fin 4) (1 : ℝ))
        (Pi.single (1 : Fin 4) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (1 : Fin 4) (1 : ℝ)))
    have hf0 : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • Pi.single (1 : Fin 4) (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using (hφ_cd.differentiable (by simp) p).hasFDerivAt
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun t : ℝ => φ (p + t • Pi.single (1 : Fin 4) (1 : ℝ))) = fun _ => 0 := by
      funext t
      exact massAdaptedCutTestFn_wave_zero_at_t0 m hm _ (by simp [p, hpe_t0 y])
    have hd : deriv (fun t : ℝ => φ (p + t • Pi.single (1 : Fin 4) (1 : ℝ))) 0 =
        (fderiv ℝ φ p) (Pi.single (1 : Fin 4) (1 : ℝ)) := hcomp.deriv
    rw [hfun, deriv_const] at hd
    exact hd.symm
  have hdd_eq : ∀ y : Fin 2 → ℝ,
      deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)) ^ 2)) 0 =
        2 * (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y)) ^ 2 := fun y => by
    let ψ : ℝ → ℝ := fun τ => φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)
    have hcurve : ContDiff ℝ ∞ (fun τ : ℝ => LinearizedAreaIdentity.poincareEdgeParam g₀ τ y) := by
      have hstd : ContDiff ℝ ∞ (fun τ : ℝ => LinearizedAreaIdentity.stdEdgeParam τ y) :=
        contDiff_pi.mpr fun i => by
          fin_cases i
          · exact contDiff_id
          · exact contDiff_id
          · exact contDiff_const
          · exact contDiff_const
      exact ((sl2c_to_lorentz g₀.2).val.mulVecLin.toContinuousLinearMap.contDiff.comp hstd).add
        contDiff_const
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ_cd.comp hcurve
    have hd1 : deriv (fun τ => (ψ τ) ^ 2) = fun τ => 2 * ψ τ * deriv ψ τ := by
      funext τ
      have h1 := ((hψ_cd.differentiable (by simp) τ).hasDerivAt.fun_pow 2).deriv
      simpa [mul_assoc] using h1
    have hψ_d1 : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_cd).2
    have hd2 : deriv (deriv (fun τ => (ψ τ) ^ 2)) 0 =
        2 * (deriv ψ 0) ^ 2 + 2 * ψ 0 * deriv (deriv ψ) 0 := by
      rw [hd1]
      have h := (((hψ_cd.differentiable (by simp) 0).hasDerivAt.const_mul 2).fun_mul
        ((hψ_d1.differentiable (by simp) 0).hasDerivAt)).deriv
      rw [h]
      ring
    have hψ0 : ψ 0 = 0 := massAdaptedCutTestFn_wave_zero_at_t0 m hm _ (hpe_t0 y)
    have hdψ0 : deriv ψ 0 = pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y) := by
      rw [deriv_poincareEdge hφ_cd g₀ y 0, hdir_g₀]
      simp [Fin.sum_univ_four, LinearizedAreaIdentity.stdNullVec, hpd1_zero y]
    rw [hd2, hψ0, hdψ0]
    ring
  have hpd0_ne : pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0) ≠ 0 := by
    rw [hpe_00]; exact hxsp
  have hpos_wald : 0 < ∫ y : Fin 2 → ℝ,
      deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)) ^ 2)) 0 := by
    have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam 0 y) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    have hpe : Continuous (LinearizedAreaIdentity.poincareEdgeParam g₀ 0) :=
      ((sl2c_to_lorentz g₀.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        2 * (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y)) ^ 2) :=
      continuous_const.mul
        (((contDiffOn_univ.mp (smooth_pd isOpen_univ hφ_cd.contDiffOn 0)).continuous.comp hpe).pow 2)
    have hint : Integrable (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ y)) ^ 2)) 0) :=
      classicalWave_poincareEdge_deriv_deriv_sq_integrable m hm f g₀ 0
    simp_rw [hdd_eq] at hint ⊢
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont hint
      (fun y => by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpd0_ne))
  have hpos_S : 0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g₀)) 0 := by
    rw [(CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g₀ 0).2.2.2.1]
    have hq_eq : ∀ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y))
          (LinearizedAreaIdentity.poincareNullDir g₀)
          (LinearizedAreaIdentity.poincareNullDir g₀) =
        (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y)) ^ 2 := fun y => by
      rw [← canonicalScalarStressEnergy_eq_classicalWaveStressEnergy,
        NullRayEntropyDerivative.canonicalScalarStressEnergy_quad_null (2 * Real.pi * m) φ
          (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y) (LinearizedAreaIdentity.poincareNullDir g₀)
          (quad_minkowskiMat_poincareNullDir g₀),
        hdir_g₀]
      simp [Fin.sum_univ_four, LinearizedAreaIdentity.stdNullVec, hpd1_zero y, φ]
    simp_rw [hq_eq]
    have hpos_half : 0 < ∫ y : Fin 2 → ℝ,
        (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 y)) ^ 2 := by
      simp_rw [hdd_eq] at hpos_wald
      rw [integral_const_mul] at hpos_wald
      linarith
    exact mul_pos (by positivity) hpos_half
  have hI_neg : quad (improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0))
      (LinearizedAreaIdentity.poincareNullDir g₀)
      (LinearizedAreaIdentity.poincareNullDir g₀) < 0 := by
    have hk0 := quad_minkowskiMat_poincareNullDir g₀
    have hmat : improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0) =
        flatDalembertian (fun z => (φ z) ^ 2) (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0) •
          minkowskiMat (d := 4) -
        Matrix.of (fun a b => pd a (pd b (fun z => (φ z) ^ 2))
          (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0)) := by
      ext a b; simp [improvementTerm, mul_comm]
    rw [hmat]
    unfold quad
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h0 : LinearizedAreaIdentity.poincareNullDir g₀ ⬝ᵥ
        (minkowskiMat (d := 4) *ᵥ LinearizedAreaIdentity.poincareNullDir g₀) = 0 := hk0
    rw [h0, mul_zero, zero_sub]
    have hsum_eq : LinearizedAreaIdentity.poincareNullDir g₀ ⬝ᵥ
          (Matrix.of (fun a b => pd a (pd b (fun z => (φ z) ^ 2))
            (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0)) *ᵥ
            LinearizedAreaIdentity.poincareNullDir g₀) =
        deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g₀ τ 0)) ^ 2)) 0 := by
      rw [deriv_deriv_poincareEdge (hφ_cd.pow 2) g₀ 0 0]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum_eq, hdd_eq 0]
    have hsq_pos : 0 < (pd 0 φ (LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0)) ^ 2 :=
      sq_pos_of_ne_zero hpd0_ne
    linarith
  exact ⟨hfne, hf0, hnotR, hnotL, g₀, hpe_t0 0, hdd_eq, hpd0_ne, hpos_wald, hpos_S, hI_neg⟩

end PrivateInfrastructure

section ImprovedStressTensorAndWaldShift

theorem improvementTerm_symm_and_conserved {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Fin 4 → ℝ) :
    (improvementTerm φ x)ᵀ = improvementTerm φ x ∧
    (∀ ν : Fin 4, PlanesToLinearizedEinstein.flatDiv (improvementTerm φ) ν x = 0) := by
  have hψ : ContDiff ℝ ∞ (fun y => (φ y) ^ 2) := hφ.pow 2
  constructor
  · ext a b
    simp only [Matrix.transpose_apply, improvementTerm, Matrix.of_apply]
    rw [minkowskiMat_symm_entry a b, pd_comm isOpen_univ hψ.contDiffOn (mem_univ x) b a]
  · intro ν
    unfold PlanesToLinearizedEinstein.flatDiv improvementTerm
    have hbox_cd : ContDiff ℝ ∞ (flatDalembertian (fun y => (φ y) ^ 2)) :=
      ContDiff.sum fun a _ => contDiff_const.mul
        (contDiffOn_univ.mp (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ.contDiffOn a) a))
    have hterm : ∀ μ : Fin 4,
        pd μ (fun y => minkowskiMat (d := 4) μ ν * flatDalembertian (fun z => (φ z) ^ 2) y -
          pd μ (pd ν (fun z => (φ z) ^ 2)) y) x =
        minkowskiMat (d := 4) μ ν * pd μ (flatDalembertian (fun z => (φ z) ^ 2)) x -
          pd μ (pd μ (pd ν (fun z => (φ z) ^ 2))) x := by
      intro μ
      have hd1 := (hbox_cd.differentiable (by simp) x).const_mul (minkowskiMat (d := 4) μ ν)
      have hd2 := differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ.contDiffOn ν) μ) (mem_univ x)
      rw [pd_sub hd1 hd2, pd_const_mul _ (hbox_cd.differentiable (by simp) x)]
    simp only [Matrix.of_apply, hterm, mul_sub, Finset.sum_sub_distrib]
    have hfirst : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
          (minkowskiMat (d := 4) μ ν * pd μ (flatDalembertian (fun z => (φ z) ^ 2)) x) =
        pd ν (flatDalembertian (fun z => (φ z) ^ 2)) x := by
      rw [Finset.sum_eq_single ν]
      · rw [← mul_assoc, minkowskiMat_diag_mul ν, one_mul]
      · intro μ _ hμν; rw [minkowskiMat_offdiag hμν, zero_mul, mul_zero]
      · simp
    have hsecond : pd ν (flatDalembertian (fun z => (φ z) ^ 2)) x =
        ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ * pd μ (pd μ (pd ν (fun z => (φ z) ^ 2))) x := by
      unfold flatDalembertian
      rw [pd_sum Finset.univ fun μ _ =>
        (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ.contDiffOn μ) μ) (mem_univ x)).const_mul _]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ.contDiffOn μ) μ) (mem_univ x))]
      have hc1 : pd ν (pd μ (pd μ (fun z => (φ z) ^ 2))) x =
          pd μ (pd ν (pd μ (fun z => (φ z) ^ 2))) x :=
        pd_comm isOpen_univ (smooth_pd isOpen_univ hψ.contDiffOn μ) (mem_univ x) ν μ
      have hc2 : pd ν (pd μ (fun z => (φ z) ^ 2)) = pd μ (pd ν (fun z => (φ z) ^ 2)) :=
        funext fun z => pd_comm isOpen_univ hψ.contDiffOn (mem_univ z) ν μ
      rw [hc1, hc2]
    rw [hfirst, hsecond, sub_self]

theorem improvedScalarStress_symm_and_conserved {M ξ : ℝ} {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (x : Fin 4 → ℝ) :
    (improvedScalarStress M ξ φ x)ᵀ = improvedScalarStress M ξ φ x ∧
    (∀ ν : Fin 4, PlanesToLinearizedEinstein.flatDiv (improvedScalarStress M ξ φ) ν x = 0) := by
  have hT_symm : (NullRayEntropyDerivative.canonicalScalarStressEnergy M φ x)ᵀ =
      NullRayEntropyDerivative.canonicalScalarStressEnergy M φ x :=
    NullRayEntropyDerivative.canonicalScalarStressEnergy_symm M φ x
  obtain ⟨hI_symm, hI_div⟩ := improvementTerm_symm_and_conserved hφ x
  have hT_div : ∀ ν : Fin 4,
      PlanesToLinearizedEinstein.flatDiv (NullRayEntropyDerivative.canonicalScalarStressEnergy M φ)
        ν x = 0 := fun ν =>
    NullRayEntropyDerivative.canonicalScalarStressEnergy_conserved ⟨hφ, heom⟩ x ν
  have hg : IsMetricOn (fun _ : Fin 4 → ℝ => minkowskiMat (d := 4)) Set.univ :=
    ⟨isOpen_univ, fun _ _ => contDiffOn_const,
      fun _ _ => by ext a b; exact minkowskiMat_symm_entry a b,
      fun _ _ => by rw [minkowskiMat_det_four]; norm_num⟩
  have hV : ContDiff ℝ ∞ (NullRayEntropyDerivative.canonicalScalarPotential M) :=
    (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  have hTs : Smooth Set.univ (NullRayEntropyDerivative.canonicalScalarStressEnergy M φ) :=
    scalarStressEnergy_smooth hg hφ.contDiffOn hV
  have hIs : Smooth Set.univ (improvementTerm φ) := fun a b => by
    have hψ : ContDiffOn ℝ ∞ (fun y => (φ y) ^ 2) Set.univ := (hφ.pow 2).contDiffOn
    have hbox : ContDiffOn ℝ ∞ (flatDalembertian (fun y => (φ y) ^ 2)) Set.univ :=
      ContDiffOn.sum fun c _ => contDiffOn_const.mul
        (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ c) c)
    exact (contDiffOn_const.mul hbox).sub (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ b) a)
  constructor
  · simp only [improvedScalarStress, Matrix.transpose_add, Matrix.transpose_smul, hT_symm, hI_symm]
  · intro ν
    unfold PlanesToLinearizedEinstein.flatDiv improvedScalarStress
    have hterm : ∀ μ : Fin 4,
        pd μ (fun y => NullRayEntropyDerivative.canonicalScalarStressEnergy M φ y μ ν +
          ξ * improvementTerm φ y μ ν) x =
        pd μ (fun y => NullRayEntropyDerivative.canonicalScalarStressEnergy M φ y μ ν) x +
          ξ * pd μ (fun y => improvementTerm φ y μ ν) x := fun μ => by
      have hTd := hTs.apply_differentiableAt isOpen_univ (mem_univ x) μ ν
      have hId := hIs.apply_differentiableAt isOpen_univ (mem_univ x) μ ν
      rw [pd_add hTd (hId.const_mul ξ), pd_const_mul ξ hId]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        pd μ (fun y => NullRayEntropyDerivative.canonicalScalarStressEnergy M φ y μ ν) x = 0 :=
      hT_div ν
    have h2 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        (ξ * pd μ (fun y => improvementTerm φ y μ ν) x) =
        ξ * PlanesToLinearizedEinstein.flatDiv (improvementTerm φ) ν x := by
      unfold PlanesToLinearizedEinstein.flatDiv
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [h1, h2, hI_div ν]
    ring

theorem linEinstein_conformalPerturb {ψ : (Fin 4 → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (x : Fin 4 → ℝ) (b d : Fin 4) :
    linRicci (conformalPerturb ψ) b d x =
      -(1 / 2) * minkowskiMat b d * flatDalembertian ψ x - pd b (pd d ψ) x ∧
    linScalarCurvature (conformalPerturb ψ) x = -(3 * flatDalembertian ψ x) ∧
    linEinstein (conformalPerturb ψ) b d x =
      minkowskiMat b d * flatDalembertian ψ x - pd b (pd d ψ) x := by
  have hh : Smooth Set.univ (conformalPerturb ψ) := fun a e => hψ.contDiffOn.mul contDiffOn_const
  have hsymm : ∀ y ∈ (Set.univ : Set (Fin 4 → ℝ)),
      (conformalPerturb ψ y)ᵀ = conformalPerturb ψ y := fun y _ => by
    ext a e
    simp only [Matrix.transpose_apply, conformalPerturb, Matrix.smul_apply, smul_eq_mul,
      minkowskiMat_symm_entry]
  have htr : ∀ y, metricTraceFlat (conformalPerturb ψ) y = 4 * ψ y := fun y => by
    rw [metricTraceFlat_eq_diag]
    simp [Fin.sum_univ_four, conformalPerturb, minkowskiMat, minkowskiDiag]
    ring
  have hlor : ∀ (μ : Fin 4) (y : Fin 4 → ℝ), lorenzDiv (conformalPerturb ψ) μ y = -(pd μ ψ y) := by
    intro μ y
    rw [lorenzDiv_eq_h_sub_trace isOpen_univ hh (mem_univ y) μ]
    have h1 : ∑ a : Fin 4, minkowskiMat (d := 4) a a *
          pd a (fun z => conformalPerturb ψ z a μ) y = pd μ ψ y := by
      rw [Finset.sum_eq_single μ]
      · have hfun : (fun z => conformalPerturb ψ z μ μ) =
            fun z => minkowskiMat (d := 4) μ μ * ψ z := by
          ext z; simp [conformalPerturb, mul_comm]
        rw [hfun, pd_const_mul _ (hψ.differentiable (by simp) y), ← mul_assoc,
          minkowskiMat_diag_mul μ, one_mul]
      · intro a _ haμ
        have hfun : (fun z => conformalPerturb ψ z a μ) = fun _ => 0 := by
          ext z; simp [conformalPerturb, minkowskiMat_offdiag haμ]
        rw [hfun, pd_const, mul_zero]
      · simp
    have h2 : pd μ (metricTraceFlat (conformalPerturb ψ)) y = 4 * pd μ ψ y := by
      have hfun : metricTraceFlat (conformalPerturb ψ) = fun z => 4 * ψ z := funext htr
      rw [hfun, pd_const_mul 4 (hψ.differentiable (by simp) y)]
    rw [h1, h2]
    ring
  have hbox : ∀ u v : Fin 4, flatDalembertian (fun y => conformalPerturb ψ y u v) x =
      minkowskiMat (d := 4) u v * flatDalembertian ψ x := by
    intro u v
    unfold flatDalembertian
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : pd a (fun y => conformalPerturb ψ y u v) =
        fun y => minkowskiMat (d := 4) u v * pd a ψ y := by
      ext y
      have hfun : (fun z => conformalPerturb ψ z u v) =
          fun z => minkowskiMat (d := 4) u v * ψ z := by
        ext z; simp [conformalPerturb, mul_comm]
      rw [hfun, pd_const_mul _ (hψ.differentiable (by simp) y)]
    rw [h1, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hψ.contDiffOn a) (mem_univ x))]
    ring
  have hric : ∀ u v : Fin 4, linRicci (conformalPerturb ψ) u v x =
      -(1 / 2) * minkowskiMat (d := 4) u v * flatDalembertian ψ x - pd u (pd v ψ) x := by
    intro u v
    rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hh hsymm (mem_univ x) u v, hbox u v]
    have hpu : pd u (lorenzDiv (conformalPerturb ψ) v) x = -(pd u (pd v ψ) x) := by
      have hfun : lorenzDiv (conformalPerturb ψ) v = fun z => (-1 : ℝ) * pd v ψ z := by
        ext z; rw [hlor v z]; ring
      rw [hfun, pd_const_mul (-1) (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ hψ.contDiffOn v) (mem_univ x))]
      ring
    have hpv : pd v (lorenzDiv (conformalPerturb ψ) u) x = -(pd v (pd u ψ) x) := by
      have hfun : lorenzDiv (conformalPerturb ψ) u = fun z => (-1 : ℝ) * pd u ψ z := by
        ext z; rw [hlor u z]; ring
      rw [hfun, pd_const_mul (-1) (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ hψ.contDiffOn u) (mem_univ x))]
      ring
    rw [hpu, hpv, pd_comm isOpen_univ hψ.contDiffOn (mem_univ x) v u]
    ring
  have hscal : linScalarCurvature (conformalPerturb ψ) x = -(3 * flatDalembertian ψ x) := by
    unfold linScalarCurvature
    have hdiag : ∀ u : Fin 4,
        ∑ v : Fin 4, minkowskiMat (d := 4) u v * linRicci (conformalPerturb ψ) u v x =
        minkowskiMat (d := 4) u u * linRicci (conformalPerturb ψ) u u x := fun u => by
      rw [Finset.sum_eq_single u]
      · intro v _ hvu; rw [minkowskiMat_offdiag (Ne.symm hvu), zero_mul]
      · simp
    simp_rw [hdiag]
    simp only [hric, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ u : Fin 4, minkowskiMat (d := 4) u u *
          (-(1 / 2) * minkowskiMat (d := 4) u u * flatDalembertian ψ x) =
        -(2 * flatDalembertian ψ x) := by
      simp [Fin.sum_univ_four, minkowskiMat, minkowskiDiag]
      ring
    rw [h1]
    change -(2 * flatDalembertian ψ x) - flatDalembertian ψ x = -(3 * flatDalembertian ψ x)
    ring
  refine ⟨hric b d, hscal, ?_⟩
  rw [linEinstein, hric b d, hscal]
  ring

theorem conformalPerturb_classicalWave_sq_admissible {m : ℝ} (hm : 0 < m)
    (c : ℝ) (f : SchwartzSpace4) :
    LinearizedAreaIdentity.AdmissiblePerturbation
      (conformalPerturb (fun y => c * (ClassicalWaveModularEnergy.classicalWave m hm f y) ^ 2)) := by
  let φ := ClassicalWaveModularEnergy.classicalWave m hm f
  let ψ : (Fin 4 → ℝ) → ℝ := fun y => c * (φ y) ^ 2
  have hφ : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul (hφ.pow 2)
  refine ⟨fun a b => hψ.contDiffOn.mul contDiffOn_const, fun x => by
    ext a b; simp [conformalPerturb, minkowskiMat_symm_entry], fun g s => ?_, fun g => ?_⟩
  · obtain ⟨C₀, hC₀_nn, hC₀⟩ := classicalWave_poincareEdge_decay m hm f g s 2
    have h1ex : ∀ a : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
        |ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a f)
          (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 := fun a =>
      classicalWave_poincareEdge_decay m hm (coordinateDeriv a f) g s 2
    have h2ex : ∀ a b : Fin 4, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin 2 → ℝ,
        |ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv a (coordinateDeriv b f))
          (LinearizedAreaIdentity.poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 := fun a b =>
      classicalWave_poincareEdge_decay m hm (coordinateDeriv a (coordinateDeriv b f)) g s 2
    choose C₁ hC₁_nn hC₁ using h1ex
    choose C₂ hC₂_nn hC₂ using h2ex
    let M : ℝ := C₀ + (∑ a : Fin 4, C₁ a) + ∑ a : Fin 4, ∑ b : Fin 4, C₂ a b
    have hM_nn : 0 ≤ M := by
      have s1 : 0 ≤ ∑ a : Fin 4, C₁ a := Finset.sum_nonneg fun a _ => hC₁_nn a
      have s2 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, C₂ a b :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC₂_nn a b
      linarith
    have hM0 : C₀ ≤ M := by
      have s1 : 0 ≤ ∑ a : Fin 4, C₁ a := Finset.sum_nonneg fun a _ => hC₁_nn a
      have s2 : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, C₂ a b :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC₂_nn a b
      linarith
    have hM1 : ∀ a : Fin 4, C₁ a ≤ M := fun a => by
      have s1 : C₁ a ≤ ∑ a' : Fin 4, C₁ a' :=
        Finset.single_le_sum (fun a' _ => hC₁_nn a') (Finset.mem_univ a)
      have s2 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, C₂ a' b' :=
        Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => hC₂_nn a' b'
      linarith
    have hM2 : ∀ a b : Fin 4, C₂ a b ≤ M := fun a b => by
      have s1 : 0 ≤ ∑ a' : Fin 4, C₁ a' := Finset.sum_nonneg fun a' _ => hC₁_nn a'
      have s2 : C₂ a b ≤ ∑ b' : Fin 4, C₂ a b' :=
        Finset.single_le_sum (fun b' _ => hC₂_nn a b') (Finset.mem_univ b)
      have s3 : (∑ b' : Fin 4, C₂ a b') ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, C₂ a' b' :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hC₂_nn a' b')
          (Finset.mem_univ a)
      linarith
    refine ⟨4 * |c| * M ^ 2, fun y a b e d => ?_⟩
    let x := LinearizedAreaIdentity.poincareEdgeParam g s y
    have hη : |minkowskiMat (d := 4) a b| ≤ 1 := by
      fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
    have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have hpow24 : (1 + ‖y‖) ^ 2 ≤ (1 + ‖y‖) ^ 4 := pow_le_pow_right₀ h1y (by decide)
    have hpow34 : (1 + ‖y‖) ^ 3 ≤ (1 + ‖y‖) ^ 4 := pow_le_pow_right₀ h1y (by decide)
    have hφ_bd : |φ x| ≤ M / (1 + ‖y‖) ^ 2 :=
      (hC₀ y).trans (div_le_div_of_nonneg_right hM0 (by positivity))
    have hpd_bd : ∀ u : Fin 4, |pd u φ x| ≤ M / (1 + ‖y‖) ^ 2 := fun u => by
      rw [ClassicalWaveModularEnergy.pd_classicalWave]
      exact (hC₁ u y).trans (div_le_div_of_nonneg_right (hM1 u) (by positivity))
    have hpd2_bd : ∀ u v : Fin 4, |pd u (pd v φ) x| ≤ M / (1 + ‖y‖) ^ 2 := fun u v => by
      have h1 : pd v φ = ClassicalWaveModularEnergy.classicalWave m hm (coordinateDeriv v f) :=
        funext (ClassicalWaveModularEnergy.pd_classicalWave m hm v f)
      rw [h1, ClassicalWaveModularEnergy.pd_classicalWave]
      exact (hC₂ u v y).trans (div_le_div_of_nonneg_right (hM2 u v) (by positivity))
    have hpd1_eq : pd e (fun z => conformalPerturb ψ z a b) x =
        minkowskiMat (d := 4) a b * (2 * c * φ x * pd e φ x) := by
      have hf1 : (fun z => conformalPerturb ψ z a b) =
          fun z => (minkowskiMat (d := 4) a b * c) * (φ z * φ z) := by
        ext z; simp [conformalPerturb, ψ, sq]; ring
      rw [hf1, pd_const_mul _ ((hφ.differentiable (by simp) x).fun_mul (hφ.differentiable (by simp) x)),
        pd_mul (hφ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      ring
    have hpd2_eq : pd e (pd d (fun z => conformalPerturb ψ z a b)) x =
        minkowskiMat (d := 4) a b *
          (2 * c * (pd e φ x * pd d φ x + φ x * pd e (pd d φ) x)) := by
      have hf1 : pd d (fun z => conformalPerturb ψ z a b) =
          fun z => (2 * minkowskiMat (d := 4) a b * c) * (φ z * pd d φ z) := by
        ext z
        have h0 : (fun w => conformalPerturb ψ w a b) =
            fun w => (minkowskiMat (d := 4) a b * c) * (φ w * φ w) := by
          ext w; simp [conformalPerturb, ψ, sq]; ring
        rw [h0, pd_const_mul _ ((hφ.differentiable (by simp) z).fun_mul (hφ.differentiable (by simp) z)),
          pd_mul (hφ.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
        ring
      have hdφ : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
      have hdpd : DifferentiableAt ℝ (pd d φ) x :=
        differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hφ.contDiffOn d) (mem_univ x)
      rw [hf1, pd_const_mul _ (hdφ.fun_mul hdpd), pd_mul hdφ hdpd]
      ring
    have hsqM : (M / (1 + ‖y‖) ^ 2) * (M / (1 + ‖y‖) ^ 2) = M ^ 2 / (1 + ‖y‖) ^ 4 := by
      rw [div_mul_div_comm, ← sq, ← pow_add]
    constructor
    · rw [hpd1_eq, abs_mul]
      calc |minkowskiMat (d := 4) a b| * |2 * c * φ x * pd e φ x|
          ≤ 1 * (2 * |c| * |φ x| * |pd e φ x|) := by
            refine mul_le_mul hη ?_ (abs_nonneg _) zero_le_one
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |c| * (M / (1 + ‖y‖) ^ 2) * (M / (1 + ‖y‖) ^ 2) := by
            rw [one_mul]
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hφ_bd (by positivity))
              (hpd_bd e) (abs_nonneg _) (by positivity)
        _ = 2 * |c| * M ^ 2 / (1 + ‖y‖) ^ 4 := by rw [mul_assoc, hsqM]; ring
        _ ≤ 4 * |c| * M ^ 2 / (1 + ‖y‖) ^ 2 := by
            have h1 : 2 * |c| * M ^ 2 / (1 + ‖y‖) ^ 4 ≤ 4 * |c| * M ^ 2 / (1 + ‖y‖) ^ 4 :=
              div_le_div_of_nonneg_right (by nlinarith [abs_nonneg c, sq_nonneg M]) (by positivity)
            exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow24)
    · rw [hpd2_eq, abs_mul]
      have hinner : |pd e φ x * pd d φ x + φ x * pd e (pd d φ) x| ≤
          2 * M ^ 2 / (1 + ‖y‖) ^ 4 := by
        have h1 : |pd e φ x * pd d φ x| ≤ M ^ 2 / (1 + ‖y‖) ^ 4 := by
          rw [abs_mul]
          calc |pd e φ x| * |pd d φ x| ≤ (M / (1 + ‖y‖) ^ 2) * (M / (1 + ‖y‖) ^ 2) :=
                mul_le_mul (hpd_bd e) (hpd_bd d) (abs_nonneg _) (by positivity)
            _ = M ^ 2 / (1 + ‖y‖) ^ 4 := hsqM
        have h2 : |φ x * pd e (pd d φ) x| ≤ M ^ 2 / (1 + ‖y‖) ^ 4 := by
          rw [abs_mul]
          calc |φ x| * |pd e (pd d φ) x| ≤ (M / (1 + ‖y‖) ^ 2) * (M / (1 + ‖y‖) ^ 2) :=
                mul_le_mul hφ_bd (hpd2_bd e d) (abs_nonneg _) (by positivity)
            _ = M ^ 2 / (1 + ‖y‖) ^ 4 := hsqM
        exact (abs_add_le _ _).trans (by linarith [show 2 * M ^ 2 / (1 + ‖y‖) ^ 4 =
          M ^ 2 / (1 + ‖y‖) ^ 4 + M ^ 2 / (1 + ‖y‖) ^ 4 by ring])
      calc |minkowskiMat (d := 4) a b| *
            |2 * c * (pd e φ x * pd d φ x + φ x * pd e (pd d φ) x)|
          ≤ 1 * (2 * |c| * (2 * M ^ 2 / (1 + ‖y‖) ^ 4)) := by
            refine mul_le_mul hη ?_ (abs_nonneg _) zero_le_one
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 4 * |c| * M ^ 2 / (1 + ‖y‖) ^ 4 := by ring
        _ ≤ 4 * |c| * M ^ 2 / (1 + ‖y‖) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow34
  · let f' := poincareActTestFn g⁻¹ f
    let φ' := ClassicalWaveModularEnergy.classicalWave m hm f'
    have hφ' : ContDiff ℝ ∞ φ' := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f'
    have hfun : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (conformalPerturb ψ)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => (-2 * c) *
          ((LinearizedAreaIdentity.nullDeriv φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) ^ 2 +
            φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) *
              LinearizedAreaIdentity.nullDeriv (LinearizedAreaIdentity.nullDeriv φ')
                (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) := by
      funext z
      have hk0 := quad_minkowskiMat_poincareNullDir g
      have hmat : LinearizedAreaIdentity.linRicciMatrix (conformalPerturb ψ)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          (-(1 / 2) * flatDalembertian ψ (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2)) •
            minkowskiMat (d := 4) -
          Matrix.of (fun a b => pd a (pd b ψ)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2)) := by
        ext a b
        simp only [LinearizedAreaIdentity.linRicciMatrix, Matrix.of_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, (linEinstein_conformalPerturb hψ _ a b).1]
        ring
      rw [hmat]
      unfold quad
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h0 : LinearizedAreaIdentity.poincareNullDir g ⬝ᵥ
          (minkowskiMat (d := 4) *ᵥ LinearizedAreaIdentity.poincareNullDir g) = 0 := hk0
      rw [h0, mul_zero, zero_sub]
      have hsum_eq : LinearizedAreaIdentity.poincareNullDir g ⬝ᵥ
            (Matrix.of (fun a b => pd a (pd b ψ)
              (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2)) *ᵥ
              LinearizedAreaIdentity.poincareNullDir g) =
          deriv (deriv (fun τ : ℝ => ψ (LinearizedAreaIdentity.poincareEdgeParam g τ z.2))) z.1 := by
        rw [deriv_deriv_poincareEdge hψ g z.2 z.1]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsum_eq]
      have hpull_ψ : (fun τ : ℝ => ψ (LinearizedAreaIdentity.poincareEdgeParam g τ z.2)) =
          fun τ => c * (φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2)) ^ 2 := by
        funext τ
        dsimp only [ψ, φ, φ', f']
        rw [ClassicalWaveModularEnergy.classicalWave_poincareActTestFn_inv m hm g f
          (LinearizedAreaIdentity.stdEdgeParam τ z.2)]
        rfl
      rw [hpull_ψ]
      have hstd_d : ∀ (F : (Fin 4 → ℝ) → ℝ), ContDiff ℝ ∞ F → ∀ τ : ℝ,
          deriv (fun u : ℝ => F (LinearizedAreaIdentity.stdEdgeParam u z.2)) τ =
            LinearizedAreaIdentity.nullDeriv F (LinearizedAreaIdentity.stdEdgeParam τ z.2) := by
        intro F hF τ
        have hline : HasDerivAt (fun u : ℝ => LinearizedAreaIdentity.stdEdgeParam u z.2)
            LinearizedAreaIdentity.stdNullVec τ := by
          rw [hasDerivAt_pi]
          intro i; fin_cases i
          · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_id' τ
          · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_id' τ
          · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_const τ (z.2 0)
          · simpa [LinearizedAreaIdentity.stdEdgeParam, LinearizedAreaIdentity.stdNullVec] using
              hasDerivAt_const τ (z.2 1)
        have hcomp := ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ hline
        have hv : LinearizedAreaIdentity.stdNullVec =
            (Pi.single (0 : Fin 4) (1 : ℝ)) + (Pi.single (1 : Fin 4) (1 : ℝ)) := by
          ext i; fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
        rw [hv, map_add] at hcomp
        exact hcomp.deriv
      have hd1 : deriv (fun τ : ℝ => c * (φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2)) ^ 2) =
          fun τ => 2 * c * φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2) *
            LinearizedAreaIdentity.nullDeriv φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2) := by
        funext τ
        have hsq : (fun u : ℝ => c * (φ' (LinearizedAreaIdentity.stdEdgeParam u z.2)) ^ 2) =
            fun u => (fun w => c * (φ' w) ^ 2) (LinearizedAreaIdentity.stdEdgeParam u z.2) := rfl
        rw [hsq, hstd_d _ (contDiff_const.mul (hφ'.pow 2)) τ]
        unfold LinearizedAreaIdentity.nullDeriv
        have hpd : ∀ a : Fin 4, pd a (fun w => c * (φ' w) ^ 2)
              (LinearizedAreaIdentity.stdEdgeParam τ z.2) =
            2 * c * φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2) *
              pd a φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2) := fun a => by
          have h0 : (fun w => c * (φ' w) ^ 2) = fun w => c * (φ' w * φ' w) :=
            funext fun w => by ring
          rw [h0, pd_const_mul c
            ((hφ'.differentiable (by simp) _).fun_mul (hφ'.differentiable (by simp) _)),
            pd_mul (hφ'.differentiable (by simp) _) (hφ'.differentiable (by simp) _)]
          ring
        rw [hpd 0, hpd 1]
        ring
      have hnd1_cd : ContDiff ℝ ∞ (LinearizedAreaIdentity.nullDeriv φ') :=
        (contDiffOn_univ.mp (smooth_pd isOpen_univ hφ'.contDiffOn 0)).add
          (contDiffOn_univ.mp (smooth_pd isOpen_univ hφ'.contDiffOn 1))
      rw [hd1]
      have hd2_eq : (fun τ : ℝ => 2 * c * φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2) *
            LinearizedAreaIdentity.nullDeriv φ' (LinearizedAreaIdentity.stdEdgeParam τ z.2)) =
          fun τ => (fun w => 2 * c * (φ' w * LinearizedAreaIdentity.nullDeriv φ' w))
            (LinearizedAreaIdentity.stdEdgeParam τ z.2) :=
        funext fun τ => by ring
      rw [hd2_eq, hstd_d _ (contDiff_const.mul (hφ'.mul hnd1_cd)) z.1]
      unfold LinearizedAreaIdentity.nullDeriv
      have hpd_p : ∀ a : Fin 4, pd a (fun w => 2 * c * (φ' w *
            (pd 0 φ' w + pd 1 φ' w))) (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) =
          2 * c * (pd a φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) *
            (pd 0 φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) +
              pd 1 φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) +
            φ' (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) *
              pd a (fun w => pd 0 φ' w + pd 1 φ' w)
                (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) := fun a => by
        have hnd1_d : DifferentiableAt ℝ (fun w => pd 0 φ' w + pd 1 φ' w)
            (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) :=
          hnd1_cd.differentiable (by simp) _
        rw [pd_const_mul (2 * c) ((hφ'.differentiable (by simp) _).fun_mul hnd1_d),
          pd_mul (hφ'.differentiable (by simp) _) hnd1_d]
      rw [hpd_p 0, hpd_p 1]
      ring
    rw [hfun]
    let f₁ : SchwartzSpace4 := coordinateDeriv 0 f' + coordinateDeriv 1 f'
    let f₂ : SchwartzSpace4 := coordinateDeriv 0 f₁ + coordinateDeriv 1 f₁
    have hnd1_eq : LinearizedAreaIdentity.nullDeriv φ' =
        ClassicalWaveModularEnergy.classicalWave m hm f₁ := by
      funext x
      unfold LinearizedAreaIdentity.nullDeriv
      rw [ClassicalWaveModularEnergy.pd_classicalWave,
        ClassicalWaveModularEnergy.pd_classicalWave,
        ← ClassicalWaveModularEnergy.classicalWave_add]
    have hnd2_eq : LinearizedAreaIdentity.nullDeriv (LinearizedAreaIdentity.nullDeriv φ') =
        ClassicalWaveModularEnergy.classicalWave m hm f₂ := by
      rw [hnd1_eq]
      funext x
      unfold LinearizedAreaIdentity.nullDeriv
      rw [ClassicalWaveModularEnergy.pd_classicalWave,
        ClassicalWaveModularEnergy.pd_classicalWave,
        ← ClassicalWaveModularEnergy.classicalWave_add]
    rw [hnd2_eq, hnd1_eq]
    have hL0 := classicalWave_stdEdge_memLp_two m hm f'
    have hL1 := classicalWave_stdEdge_memLp_two m hm f₁
    have hL2 := classicalWave_stdEdge_memLp_two m hm f₂
    have ht1 : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        (ClassicalWaveModularEnergy.classicalWave m hm f₁
          (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) ^ 2) :=
      (hL1.integrable_mul hL1).congr (Filter.Eventually.of_forall fun z => (sq _).symm)
    have ht2 : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
        ClassicalWaveModularEnergy.classicalWave m hm f'
          (LinearizedAreaIdentity.stdEdgeParam z.1 z.2) *
        ClassicalWaveModularEnergy.classicalWave m hm f₂
          (LinearizedAreaIdentity.stdEdgeParam z.1 z.2)) :=
      hL0.integrable_mul hL2
    exact (ht1.add ht2).const_mul (-2 * c)

theorem conformalPerturb_area_and_accel {G ξ : ℝ} (hG : G ≠ 0)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : PoincareCover) (s : ℝ) :
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    (∀ x a b, linEinstein hconf a b x = 8 * Real.pi * G * (ξ * improvementTerm φ x a b)) ∧
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea hconf g s / (4 * G) =
      waldCorrection ξ φ g s ∧
    LinearizedAreaIdentity.areaAccel hconf g s / (4 * G) = waldCorrectionAccel ξ φ g s := by
  intro hconf
  have hψ : ContDiff ℝ ∞ (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) :=
    contDiff_const.mul (hφ.pow 2)
  refine ⟨?_, ?_, ?_⟩
  · intro x b d
    simp only [improvementTerm, Matrix.of_apply]
    rw [(linEinstein_conformalPerturb hψ x b d).2.2]
    have hpd2 : ∀ u v : Fin 4,
        pd u (pd v (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)) x =
          (8 * Real.pi * G * ξ) * pd u (pd v (fun y => (φ y) ^ 2)) x := fun u v => by
      have h1 : pd v (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) =
          fun y => (8 * Real.pi * G * ξ) * pd v (fun z => (φ z) ^ 2) y :=
        funext fun y => pd_const_mul _ ((hφ.pow 2).differentiable (by simp) y) v
      rw [h1, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hφ.pow 2).contDiffOn v) (mem_univ x))]
    have hbox : flatDalembertian (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) x =
        (8 * Real.pi * G * ξ) * flatDalembertian (fun y => (φ y) ^ 2) x := by
      unfold flatDalembertian
      simp only [hpd2]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hbox, hpd2 b d]
    ring
  · unfold CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
      LinearizedAreaIdentity.firstOrderArea waldCorrection
    have hedge : ∀ y : Fin 2 → ℝ,
        LinearizedAreaIdentity.edgePoint 0 s y = LinearizedAreaIdentity.stdEdgeParam s y := by
      intro y; ext i; fin_cases i <;> simp [LinearizedAreaIdentity.edgePoint,
        LinearizedAreaIdentity.stdEdgeParam]
    have hfun : (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) =
        fun y => (16 * Real.pi * G * ξ) *
          (φ (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2 := by
      funext y
      rw [hedge y, pullbackPerturbation_conformal]
      simp [conformalPerturb, minkowskiMat, minkowskiDiag, LinearizedAreaIdentity.poincareEdgeParam]
      ring
    rw [hfun, integral_const_mul]
    field_simp [hG]
    ring
  · unfold LinearizedAreaIdentity.areaAccel waldCorrectionAccel
    have hfun : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ =>
          LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3)) s) =
        fun y => (16 * Real.pi * G * ξ) *
          deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s := by
      funext y
      have hinner : (fun τ : ℝ =>
          LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.stdEdgeParam τ y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.stdEdgeParam τ y) 3 3) =
          fun τ => (16 * Real.pi * G * ξ) *
            (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2 := by
        funext τ
        rw [pullbackPerturbation_conformal]
        simp [conformalPerturb, minkowskiMat, minkowskiDiag,
          LinearizedAreaIdentity.poincareEdgeParam]
        ring
      rw [hinner]
      have hd1 : deriv (fun τ : ℝ => (16 * Real.pi * G * ξ) *
            (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2) =
          fun τ => (16 * Real.pi * G * ξ) *
            deriv (fun u : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g u y)) ^ 2) τ :=
        funext fun τ => deriv_const_mul_field _
      rw [hd1, deriv_const_mul_field]
    rw [hfun, integral_const_mul]
    field_simp [hG]
    ring

theorem wald_corrected_plane_identity {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
      (LinearizedAreaIdentity.areaAccel h g s / (4 * G) -
        waldCorrectionAccel ξ (ClassicalWaveModularEnergy.classicalWave m hm f) g s) =
      -(1 / (4 * G)) *
        ∫ y : Fin 2 → ℝ,
          quad (LinearizedAreaIdentity.linEinsteinMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g s y) -
            (8 * Real.pi * G) •
              improvedScalarStress (2 * Real.pi * m) ξ
                (ClassicalWaveModularEnergy.classicalWave m hm f)
                (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) := by
  let φ := ClassicalWaveModularEnergy.classicalWave m hm f
  have hφ : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hk0 := quad_minkowskiMat_poincareNullDir g
  have hI_pt : ∀ y : Fin 2 → ℝ,
      quad (improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) =
      -(deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s) := by
    intro y
    rw [deriv_deriv_poincareEdge (hφ.pow 2) g y s]
    have hmat : improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        flatDalembertian (fun z => (φ z) ^ 2) (LinearizedAreaIdentity.poincareEdgeParam g s y) •
          minkowskiMat (d := 4) -
        Matrix.of (fun a b => pd a (pd b (fun z => (φ z) ^ 2))
          (LinearizedAreaIdentity.poincareEdgeParam g s y)) := by
      ext a b; simp [improvementTerm, mul_comm]
    rw [hmat]
    unfold quad
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : LinearizedAreaIdentity.poincareNullDir g ⬝ᵥ
        (minkowskiMat (d := 4) *ᵥ LinearizedAreaIdentity.poincareNullDir g) = 0 := hk0
    rw [h1, mul_zero, zero_sub]
    apply congrArg Neg.neg
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) := by
    obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    let C₁ : ℝ := max C 0
    let k := LinearizedAreaIdentity.poincareNullDir g
    have haff : Continuous (LinearizedAreaIdentity.poincareEdgeParam g s) := by
      have hstd : Continuous (fun y : Fin 2 → ℝ => LinearizedAreaIdentity.stdEdgeParam s y) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_const
          · exact continuous_apply 0
          · exact continuous_apply 1
      exact ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp hstd).add
        continuous_const
    have hric_cont : Continuous (LinearizedAreaIdentity.linRicciMatrix h) :=
      continuous_pi fun b => continuous_pi fun d =>
        continuousOn_univ.mp
          (PlanesToLinearizedEinstein.smooth_linRicciMatrix isOpen_univ hh.smooth b d).continuousOn
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) := by
      have heq : (fun y : Fin 2 → ℝ =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g s y)) k k) =
          fun y => ∑ a : Fin 4, ∑ b : Fin 4,
            k a * (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam g s y) a b * k b) := by
        funext y; simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [heq]
      refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
      exact continuous_const.mul
        (((continuous_apply b).comp ((continuous_apply a).comp (hric_cont.comp haff))).mul
          continuous_const)
    refine (integrable_inv_one_add_norm_cube_fin2.const_mul (128 * ‖k‖ ^ 2 * C₁)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    let x := LinearizedAreaIdentity.poincareEdgeParam g s y
    have hpos : 0 < (1 + ‖y‖) ^ 3 := by positivity
    have hpd2 : ∀ a b c d : Fin 4, |pd c (pd d (fun z => h z a b)) x| ≤ C₁ / (1 + ‖y‖) ^ 3 :=
      fun a b c d => (hC y a b c d).2.trans (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
    have hmink (a : Fin 4) : |minkowskiMat (d := 4) a a| = 1 := by
      fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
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
              (pd a (pd b (fun z => h z d a)) x) (pd a (pd a (fun z => h z d b)) x)
            have b1 := hpd2 d a a b; have b2 := hpd2 d b a a
            have b3 := hpd2 a a d b; have b4 := hpd2 a b d a
            linarith
        _ = 8 * (C₁ / (1 + ‖y‖) ^ 3) := by simp; ring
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
      _ ≤ ∑ _a : Fin 4, ∑ _b : Fin 4, ‖k‖ * (8 * (C₁ / (1 + ‖y‖) ^ 3) * ‖k‖) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (hk_bd a)
            (mul_le_mul (hric_bd a b) (hk_bd b) (abs_nonneg _) (by positivity))
            (by positivity) (norm_nonneg k)
      _ = 128 * ‖k‖ ^ 2 * C₁ * (1 / (1 + ‖y‖) ^ 3) := by simp; ring
  have hT_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) := by
    let f' := poincareActTestFn g⁻¹ f
    have hfun : (fun y : Fin 2 → ℝ =>
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun y => (ClassicalWaveModularEnergy.classicalWave m hm
            (coordinateDeriv 0 f' + coordinateDeriv 1 f')
            (LinearizedAreaIdentity.stdEdgeParam s y)) ^ 2 := by
      funext y
      have hcov := ClassicalWaveModularEnergy.classicalWaveStressEnergy_poincareActTestFn_inv
        m hm g f (LinearizedAreaIdentity.stdEdgeParam s y)
      have hq : quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f'
            (LinearizedAreaIdentity.stdEdgeParam s y))
          LinearizedAreaIdentity.stdNullVec LinearizedAreaIdentity.stdNullVec =
          quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
        dsimp only [LinearizedAreaIdentity.poincareEdgeParam,
          LinearizedAreaIdentity.poincareNullDir, lorentzAction]
        rw [hcov]
        exact quad_congr (sl2c_to_lorentz g.2).val _ _ _
      rw [← hq, ← canonicalScalarStressEnergy_eq_classicalWaveStressEnergy,
        NullRayEntropyDerivative.canonicalScalarStressEnergy_quad_null (2 * Real.pi * m)
          (ClassicalWaveModularEnergy.classicalWave m hm f')
          (LinearizedAreaIdentity.stdEdgeParam s y) LinearizedAreaIdentity.stdNullVec
          (by simp [quad, LinearizedAreaIdentity.stdNullVec, minkowskiMat, minkowskiDiag,
                Matrix.mulVec, dotProduct, Fin.sum_univ_four])]
      simp only [Fin.sum_univ_four, LinearizedAreaIdentity.stdNullVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
        ClassicalWaveModularEnergy.pd_classicalWave, ClassicalWaveModularEnergy.classicalWave_add]
    rw [hfun]
    have hpe1 : ∀ y : Fin 2 → ℝ,
        LinearizedAreaIdentity.poincareEdgeParam (0, 1) s y =
          LinearizedAreaIdentity.stdEdgeParam s y := fun y => by
      simp [LinearizedAreaIdentity.poincareEdgeParam, lorentzAction, map_one,
        RestrictedLorentzGroup.one_val]
    simpa only [hpe1] using
      classicalWave_poincareEdge_sq_integrable m hm
        (coordinateDeriv 0 f' + coordinateDeriv 1 f') (0, 1) s
  have h2_int := classicalWave_poincareEdge_deriv_deriv_sq_integrable m hm f g s
  have hdiff_pt : ∀ y : Fin 2 → ℝ,
      quad (LinearizedAreaIdentity.linEinsteinMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y) -
        (8 * Real.pi * G) •
          improvedScalarStress (2 * Real.pi * m) ξ φ
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) =
      quad (LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) -
      (8 * Real.pi * G) *
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) +
      (8 * Real.pi * G * ξ) *
        deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s := by
    intro y
    have hlin : quad (LinearizedAreaIdentity.linEinsteinMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y) -
        (8 * Real.pi * G) •
          improvedScalarStress (2 * Real.pi * m) ξ φ
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) =
        quad (LinearizedAreaIdentity.linEinsteinMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) -
        (8 * Real.pi * G) *
          (quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
              (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) +
          ξ * quad (improvementTerm φ (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g)) := by
      unfold quad improvedScalarStress
      rw [canonicalScalarStressEnergy_eq_classicalWaveStressEnergy]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [hlin, quad_linEinstein_eq_linRicci_null h _ _ hk0, hI_pt y]
    ring
  have hdiff_fun : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linEinsteinMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y) -
        (8 * Real.pi * G) •
          improvedScalarStress (2 * Real.pi * m) ξ
            (ClassicalWaveModularEnergy.classicalWave m hm f)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) =
      fun y =>
        quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) -
        (8 * Real.pi * G) *
          quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
              (LinearizedAreaIdentity.poincareEdgeParam g s y))
            (LinearizedAreaIdentity.poincareNullDir g)
            (LinearizedAreaIdentity.poincareNullDir g) +
        (8 * Real.pi * G * ξ) *
          deriv (deriv (fun τ : ℝ => (φ (LinearizedAreaIdentity.poincareEdgeParam g τ y)) ^ 2)) s :=
    funext hdiff_pt
  rw [hdiff_fun]
  have hsub_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linRicciMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g) -
      8 * Real.pi * G *
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) :=
    hR_int.sub (hT_int.const_mul (8 * Real.pi * G))
  rw [integral_add hsub_int (h2_int.const_mul (8 * Real.pi * G * ξ)),
    integral_sub hR_int (hT_int.const_mul (8 * Real.pi * G)),
    integral_const_mul, integral_const_mul,
    LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh g s,
    (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy_hasDerivAt_second hm f g s).2.2.2.1]
  unfold waldCorrectionAccel
  field_simp [hG.ne']
  ring

theorem improved_tensor_plane_discrepancy {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f : SchwartzSpace4) (g : PoincareCover) (s : ℝ)
    (heq : ∀ x a b, linEinstein h a b x =
      8 * Real.pi * G *
        improvedScalarStress (2 * Real.pi * m) ξ
          (ClassicalWaveModularEnergy.classicalWave m hm f) x a b) :
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
      LinearizedAreaIdentity.areaAccel h g s / (4 * G) =
      waldCorrectionAccel ξ (ClassicalWaveModularEnergy.classicalWave m hm f) g s ∧
    deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
      (LinearizedAreaIdentity.areaAccel h g s / (4 * G) -
        waldCorrectionAccel ξ (ClassicalWaveModularEnergy.classicalWave m hm f) g s) = 0 := by
  have hid := wald_corrected_plane_identity (ξ := ξ) hm hG hh f g s
  have hzero : (fun y : Fin 2 → ℝ =>
      quad (LinearizedAreaIdentity.linEinsteinMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y) -
        (8 * Real.pi * G) •
          improvedScalarStress (2 * Real.pi * m) ξ
            (ClassicalWaveModularEnergy.classicalWave m hm f)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
        (LinearizedAreaIdentity.poincareNullDir g)
        (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
    funext y
    have hmat : LinearizedAreaIdentity.linEinsteinMatrix h
          (LinearizedAreaIdentity.poincareEdgeParam g s y) =
        (8 * Real.pi * G) •
          improvedScalarStress (2 * Real.pi * m) ξ
            (ClassicalWaveModularEnergy.classicalWave m hm f)
            (LinearizedAreaIdentity.poincareEdgeParam g s y) := by
      ext a b
      exact heq _ a b
    rw [hmat, sub_self]
    simp [quad]
  rw [hzero, integral_zero, mul_zero] at hid
  exact ⟨by linarith, hid⟩

theorem improved_tensor_plain_area_equivalence_fails_unconditional
    {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G) (hξ : ξ ≠ 0) :
    ∃ (f : SchwartzSpace4) (g₀ : PoincareCover)
      (h₀ h_imp : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      let φ := ClassicalWaveModularEnergy.classicalWave m hm f
      f ≠ 0 ∧ f 0 ≠ 0 ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g₀)) 0 ∧
      waldCorrectionAccel ξ φ g₀ 0 ≠ 0 ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₀ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h_imp ∧
      (∀ g s,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G) = 0) ∧
      ¬ (∀ x a b, linEinstein h₀ a b x =
        8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b) ∧
      ¬ ((∀ g s,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G) = 0) ↔
        (∀ x a b, linEinstein h₀ a b x =
          8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b)) ∧
      (∀ x a b, linEinstein h_imp a b x =
        8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b) ∧
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g₀)) 0 +
        LinearizedAreaIdentity.areaAccel h_imp g₀ 0 / (4 * G) ≠ 0 ∧
      ¬ ((∀ g s,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h_imp g s / (4 * G) = 0) ↔
        (∀ x a b, linEinstein h_imp a b x =
          8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b)) := by
  obtain ⟨hfne, hf0, hnotR, hnotL, g₀, _, _, _, hpos_wald, hpos_S, hI_neg⟩ :=
    exists_edge_cutting_t0_wave m hm
  let f := massAdaptedCutTestFn m hm
  let φ := ClassicalWaveModularEnergy.classicalWave m hm f
  let h₀ := LinearizedEinsteinExistence.gravitySolution m hm G f
  let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
  let h_imp : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => h₀ x + hconf x
  have hh₀_adm : LinearizedAreaIdentity.AdmissiblePerturbation h₀ :=
    admissible_of_existence (LinearizedEinsteinExistence.gravitySolution_admissible m hm G f)
  have hconf_adm : LinearizedAreaIdentity.AdmissiblePerturbation hconf :=
    conformalPerturb_classicalWave_sq_admissible hm (8 * Real.pi * G * ξ) f
  have hhimp_adm : LinearizedAreaIdentity.AdmissiblePerturbation h_imp :=
    admissible_add hh₀_adm hconf_adm
  have hh₀_ein : ∀ x a b, linEinstein h₀ a b x =
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b := by
    intro x a b
    have h1 := LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm G f x a b
    rwa [classicalWaveStressEnergy_existence_eq] at h1
  have hh₀_S1 : ∀ g s,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G) = 0 :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh₀_adm f).mpr hh₀_ein
  have hwald_ne : waldCorrectionAccel ξ φ g₀ 0 ≠ 0 := by
    unfold waldCorrectionAccel
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ) hpos_wald.ne'
  have hconf_props :=
    conformalPerturb_area_and_accel (ξ := ξ) hG.ne'
      (ClassicalWaveModularEnergy.contDiff_classicalWave m hm f) g₀ 0
  have hhimp_ein : ∀ x a b, linEinstein h_imp a b x =
      8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b := fun x a b => by
    rw [linEinstein_add hh₀_adm.smooth hconf_adm.smooth a b x, hh₀_ein x a b,
      hconf_props.1 x a b]
    unfold improvedScalarStress
    rw [canonicalScalarStressEnergy_eq_classicalWaveStressEnergy]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hh₀_not_imp : ¬ (∀ x a b, linEinstein h₀ a b x =
      8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b) := by
    intro himp
    let x₀ := LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0
    have hmat : (8 * Real.pi * G * ξ) • improvementTerm φ x₀ = 0 := by
      ext a b
      have h1 := (hh₀_ein x₀ a b).symm.trans (himp x₀ a b)
      unfold improvedScalarStress at h1
      rw [canonicalScalarStressEnergy_eq_classicalWaveStressEnergy] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1 ⊢
      linarith
    have hq := congrArg (fun M => quad M (LinearizedAreaIdentity.poincareNullDir g₀)
      (LinearizedAreaIdentity.poincareNullDir g₀)) hmat
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.zero_mulVec,
      dotProduct_zero] at hq
    have hcoef : 8 * Real.pi * G * ξ ≠ 0 :=
      mul_ne_zero (by positivity) hξ
    exact hI_neg.ne ((mul_eq_zero.mp hq).resolve_left hcoef)
  have hhimp_not_S1 : deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g₀)) 0 +
      LinearizedAreaIdentity.areaAccel h_imp g₀ 0 / (4 * G) ≠ 0 := by
    rw [(improved_tensor_plane_discrepancy hm hG hhimp_adm f g₀ 0 hhimp_ein).1]
    exact hwald_ne
  refine ⟨f, g₀, h₀, h_imp, hfne, hf0, hnotR, hnotL, hpos_S, hwald_ne, hh₀_adm, hhimp_adm,
    hh₀_S1, hh₀_not_imp, fun hiff => hh₀_not_imp (hiff.mp hh₀_S1),
    hhimp_ein, hhimp_not_S1, fun hiff => hhimp_not_S1 (hiff.mpr hhimp_ein g₀ 0)⟩

theorem wald_entropy_shift_pointwise_and_equiv {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    let φ := ClassicalWaveModularEnergy.classicalWave m hm f
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    let h₀ := fun x => h x - hconf x
    LinearizedAreaIdentity.AdmissiblePerturbation h₀ ∧
    (∀ g s,
      LinearizedAreaIdentity.areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s =
        LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G)) ∧
    (∀ g s,
      Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 3 3) →
      CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s / (4 * G) -
          waldCorrection ξ φ g s =
        CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h₀ g s / (4 * G)) ∧
    ((∀ g s,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          (LinearizedAreaIdentity.areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0) ↔
      (∀ x a b, linEinstein h a b x =
        8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b)) := by
  intro φ hconf h₀
  have hφ : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hconf_adm : LinearizedAreaIdentity.AdmissiblePerturbation hconf :=
    conformalPerturb_classicalWave_sq_admissible hm (8 * Real.pi * G * ξ) f
  have hh₀ : LinearizedAreaIdentity.AdmissiblePerturbation h₀ := admissible_sub hh hconf_adm
  have hconf_props := conformalPerturb_area_and_accel (ξ := ξ) hG.ne' hφ
  have harea_shift : ∀ g s,
      LinearizedAreaIdentity.areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s =
        LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G) := fun g s => by
    rw [← (hconf_props g s).2.2, areaAccel_sub hh hconf_adm g s]
    ring
  have hfirst_shift : ∀ g s,
      Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.stdEdgeParam s y) 3 3) →
      CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s / (4 * G) -
          waldCorrection ξ φ g s =
        CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h₀ g s / (4 * G) := by
    intro g s hinth
    rw [← (hconf_props g s).2.1]
    have hedge : ∀ y : Fin 2 → ℝ,
        LinearizedAreaIdentity.edgePoint 0 s y = LinearizedAreaIdentity.stdEdgeParam s y := by
      intro y; ext i; fin_cases i <;> simp [LinearizedAreaIdentity.edgePoint,
        LinearizedAreaIdentity.stdEdgeParam]
    have hpt : ∀ y : Fin 2 → ℝ,
        LinearizedAreaIdentity.pullbackPerturbation g h₀
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h₀
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3 =
        (LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) -
        (LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) := fun y => by
      change (LinearizedAreaIdentity.pullbackPerturbation g (fun z => h z - hconf z)
            (LinearizedAreaIdentity.edgePoint 0 s y)) 2 2 +
          (LinearizedAreaIdentity.pullbackPerturbation g (fun z => h z - hconf z)
            (LinearizedAreaIdentity.edgePoint 0 s y)) 3 3 = _
      rw [pullbackPerturbation_sub]
      simp [Matrix.sub_apply]; ring
    have hint_conf : Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g hconf
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) := by
      have heq : (fun y : Fin 2 → ℝ =>
          LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
            LinearizedAreaIdentity.pullbackPerturbation g hconf
              (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) =
          fun y => (16 * Real.pi * G * ξ) *
            (φ (LinearizedAreaIdentity.poincareEdgeParam g s y)) ^ 2 := by
        funext y
        rw [hedge y, pullbackPerturbation_conformal]
        simp [conformalPerturb, minkowskiMat, minkowskiDiag,
          LinearizedAreaIdentity.poincareEdgeParam]
        ring
      rw [heq]
      exact (classicalWave_poincareEdge_sq_integrable m hm f g s).const_mul _
    have hinth' : Integrable (fun y : Fin 2 → ℝ =>
        LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.edgePoint 0 s y) 2 2 +
          LinearizedAreaIdentity.pullbackPerturbation g h
            (LinearizedAreaIdentity.edgePoint 0 s y) 3 3) := by
      simpa only [hedge] using hinth
    have hA_diff : CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h₀ g s =
        CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g s -
          CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea hconf g s := by
      unfold CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
        LinearizedAreaIdentity.firstOrderArea
      simp_rw [hpt]
      rw [integral_sub hinth' hint_conf]
      ring
    rw [hA_diff]
    ring
  have heq_ein :
      (∀ x a b, linEinstein h a b x =
        8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b) ↔
      (∀ x a b, linEinstein h₀ a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
    refine forall₃_congr fun x a b => ?_
    have hsub := linEinstein_sub hh.smooth hconf_adm.smooth a b x
    have hc := (hconf_props (0, 1) 0).1 x a b
    unfold improvedScalarStress
    rw [canonicalScalarStressEnergy_eq_classicalWaveStressEnergy]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    constructor <;> intro he <;> linarith
  have heq_S1 :
      (∀ g s, deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          (LinearizedAreaIdentity.areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0) ↔
      (∀ g s, deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h₀ g s / (4 * G) = 0) := by
    refine forall₂_congr fun g s => ?_
    rw [harea_shift g s]
  have hbase :=
    CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh₀ f
  exact ⟨hh₀, harea_shift, hfirst_shift, heq_S1.trans (hbase.trans heq_ein.symm)⟩

theorem wald_entropy_shift_nonzero_witness {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G) (hξ : ξ ≠ 0) :
    ∃ (f : SchwartzSpace4) (h_imp : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      let φ := ClassicalWaveModularEnergy.classicalWave m hm f
      f ≠ 0 ∧ (∃ x, φ x ≠ 0) ∧ (∃ x, h_imp x ≠ 0) ∧
      (∃ g s, waldCorrectionAccel ξ φ g s ≠ 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h_imp ∧
      (∀ x a b, linEinstein h_imp a b x =
        8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b) ∧
      (∀ g s,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          (LinearizedAreaIdentity.areaAccel h_imp g s / (4 * G) -
            waldCorrectionAccel ξ φ g s) = 0) := by
  obtain ⟨hfne, _, _, _, g₀, hx0_t0, _, hpd0_ne, hpos_wald, _, _⟩ :=
    exists_edge_cutting_t0_wave m hm
  let f := massAdaptedCutTestFn m hm
  let φ := ClassicalWaveModularEnergy.classicalWave m hm f
  let h₀ := LinearizedEinsteinExistence.gravitySolution m hm G f
  let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
  let h_imp : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => h₀ x + hconf x
  have hh₀_adm : LinearizedAreaIdentity.AdmissiblePerturbation h₀ :=
    admissible_of_existence (LinearizedEinsteinExistence.gravitySolution_admissible m hm G f)
  have hconf_adm : LinearizedAreaIdentity.AdmissiblePerturbation hconf :=
    conformalPerturb_classicalWave_sq_admissible hm (8 * Real.pi * G * ξ) f
  have hhimp_adm : LinearizedAreaIdentity.AdmissiblePerturbation h_imp :=
    admissible_add hh₀_adm hconf_adm
  have hφ_cd : ContDiff ℝ ∞ φ := ClassicalWaveModularEnergy.contDiff_classicalWave m hm f
  have hhimp_ein : ∀ x a b, linEinstein h_imp a b x =
      8 * Real.pi * G * improvedScalarStress (2 * Real.pi * m) ξ φ x a b := fun x a b => by
    have h0e : linEinstein h₀ a b x =
        8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b := by
      have h1 := LinearizedEinsteinExistence.gravitySolution_linearized_einstein m hm G f x a b
      rwa [classicalWaveStressEnergy_existence_eq] at h1
    rw [linEinstein_add hh₀_adm.smooth hconf_adm.smooth a b x, h0e,
      (conformalPerturb_area_and_accel hG.ne' hφ_cd g₀ 0).1 x a b]
    dsimp only [φ]
    simp only [improvedScalarStress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      canonicalScalarStressEnergy_eq_classicalWaveStressEnergy]
    ring
  have hwald_S1 :=
    (wald_entropy_shift_pointwise_and_equiv (ξ := ξ) hm hG hhimp_adm f).2.2.2.mpr hhimp_ein
  have hwald_ne : waldCorrectionAccel ξ φ g₀ 0 ≠ 0 := by
    unfold waldCorrectionAccel
    exact mul_ne_zero (mul_ne_zero (by positivity) hξ) hpos_wald.ne'
  have hfn_ne : massShellRestrictionFn m hm f ≠ 0 := fun h0 => by
    have hpos := massAdaptedCutTestFn_re_pos m hm
    have hzero := congrFun h0 0
    rw [hzero, Pi.zero_apply, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨⟨xφ, hxφ⟩, _, _, _⟩ :=
    LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m hm G hG f hfn_ne
  rw [classicalWave_existence_eq] at hxφ
  let x₀ := LinearizedAreaIdentity.poincareEdgeParam g₀ 0 0
  have hspatial_pd_zero : ∀ {F : MinkowskiSpace → ℝ}, ContDiff ℝ ∞ F →
      (∀ x : MinkowskiSpace, x 0 = 0 → F x = 0) →
      ∀ (i : Fin 4), i ≠ 0 → ∀ x : MinkowskiSpace, x 0 = 0 → pd i F x = 0 := by
    intro F hF hF0 i hi x hx
    have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
    have hf0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using (hF.differentiable (by simp) x).hasFDerivAt
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ))) = fun _ => 0 := funext fun t =>
      hF0 _ (by simp [hx, Pi.single_eq_of_ne (Ne.symm hi)])
    have hd : deriv (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ))) 0 =
        (fderiv ℝ F x) (Pi.single i (1 : ℝ)) := hcomp.deriv
    rw [hfun, deriv_const] at hd
    exact hd.symm
  have hφ0_t0 : ∀ x : MinkowskiSpace, x 0 = 0 → φ x = 0 := massAdaptedCutTestFn_wave_zero_at_t0 m hm
  have hφ_sp : ∀ i : Fin 4, i ≠ 0 → pd i φ x₀ = 0 := fun i hi =>
    hspatial_pd_zero hφ_cd hφ0_t0 i hi x₀ hx0_t0
  have hφsq_sp2 : ∀ i : Fin 4, i ≠ 0 → pd i (pd i (fun z => (φ z) ^ 2)) x₀ = 0 := fun i hi =>
    hspatial_pd_zero (contDiffOn_univ.mp (smooth_pd isOpen_univ (hφ_cd.pow 2).contDiffOn i))
      (fun x hx => hspatial_pd_zero (hφ_cd.pow 2) (fun y hy => by rw [hφ0_t0 y hy]; ring) i hi x hx)
      i hi x₀ hx0_t0
  have hI00 : improvementTerm φ x₀ 0 0 = 0 := by
    simp [improvementTerm, flatDalembertian, Fin.sum_univ_four, minkowskiMat, minkowskiDiag,
      hφsq_sp2 1 (by decide), hφsq_sp2 2 (by decide), hφsq_sp2 3 (by decide)]
  have hT00 : 0 < NullRayEntropyDerivative.canonicalScalarStressEnergy (2 * Real.pi * m) φ x₀ 0 0 := by
    unfold NullRayEntropyDerivative.canonicalScalarStressEnergy scalarStressEnergy
      scalarKinetic NullRayEntropyDerivative.canonicalScalarPotential
    simp only [Matrix.of_apply, minkowskiMat_inv_four]
    simp [minkowskiMat, minkowskiDiag, Fin.sum_univ_four,
      hφ0_t0 x₀ hx0_t0, hφ_sp 1 (by decide), hφ_sp 2 (by decide), hφ_sp 3 (by decide)]
    have hsq_pos : 0 < (pd 0 φ x₀) ^ 2 := sq_pos_of_ne_zero hpd0_ne
    nlinarith
  have hhimp_ne : ∃ x, h_imp x ≠ 0 := by
    by_contra hnone
    have hall0 : h_imp = 0 := funext fun x => by by_contra hne; exact hnone ⟨x, hne⟩
    have hE00 := hhimp_ein x₀ 0 0
    rw [hall0, linEinstein_zero] at hE00
    have himp00 : improvedScalarStress (2 * Real.pi * m) ξ φ x₀ 0 0 =
        NullRayEntropyDerivative.canonicalScalarStressEnergy (2 * Real.pi * m) φ x₀ 0 0 := by
      simp [improvedScalarStress, hI00]
    rw [himp00] at hE00
    have hpos : 0 < 8 * Real.pi * G *
        NullRayEntropyDerivative.canonicalScalarStressEnergy (2 * Real.pi * m) φ x₀ 0 0 :=
      mul_pos (by positivity) hT00
    linarith
  exact ⟨f, h_imp, hfne, ⟨xφ, hxφ⟩, hhimp_ne, ⟨g₀, 0, hwald_ne⟩, hhimp_adm, hhimp_ein, hwald_S1⟩

end ImprovedStressTensorAndWaldShift

section PureGaugeControl

theorem linRiemann_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (x : Fin 4 → ℝ) :
    (LinearizedAreaIdentity.pureGauge ξ x)ᵀ = LinearizedAreaIdentity.pureGauge ξ x ∧
    (∀ a b c d : Fin 4, linRiemann (LinearizedAreaIdentity.pureGauge ξ) a b c d x = 0) ∧
    (∀ b d : Fin 4, linRicci (LinearizedAreaIdentity.pureGauge ξ) b d x = 0) ∧
    linScalarCurvature (LinearizedAreaIdentity.pureGauge ξ) x = 0 ∧
    (∀ b d : Fin 4, linEinstein (LinearizedAreaIdentity.pureGauge ξ) b d x = 0) := by
  have hh : Smooth Set.univ (LinearizedAreaIdentity.pureGauge ξ) := fun a b =>
    (smooth_pd isOpen_univ (hξ b).contDiffOn a).add (smooth_pd isOpen_univ (hξ a).contDiffOn b)
  have hsymm : (LinearizedAreaIdentity.pureGauge ξ x)ᵀ = LinearizedAreaIdentity.pureGauge ξ x := by
    ext a b
    simp only [Matrix.transpose_apply, LinearizedAreaIdentity.pureGauge, Matrix.of_apply]
    ring
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => LinearizedAreaIdentity.pureGauge ξ y i j)) x =
        pd u (pd v (pd i (fun y => ξ y j))) x + pd u (pd v (pd j (fun y => ξ y i))) x := by
    intro u v i j
    have h1 : pd v (fun y => LinearizedAreaIdentity.pureGauge ξ y i j) =
        fun y => pd v (pd i (fun z => ξ z j)) y + pd v (pd j (fun z => ξ z i)) y := by
      ext y
      exact pd_add
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hξ j).contDiffOn i)
          (mem_univ y))
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hξ i).contDiffOn j)
          (mem_univ y)) v
    rw [h1, pd_add
      (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hξ j).contDiffOn i) v) (mem_univ x))
      (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hξ i).contDiffOn j) v) (mem_univ x))]
  have hpd3_comm : ∀ (p q r k : Fin 4),
      pd p (pd q (pd r (fun y => ξ y k))) x = pd r (pd q (pd p (fun y => ξ y k))) x := by
    intro p q r k
    have hc1 : pd q (pd r (fun y => ξ y k)) = pd r (pd q (fun y => ξ y k)) :=
      funext fun y => pd_comm isOpen_univ (hξ k).contDiffOn (mem_univ y) q r
    have hc2 : pd p (pd r (pd q (fun y => ξ y k))) x = pd r (pd p (pd q (fun y => ξ y k))) x :=
      pd_comm isOpen_univ (smooth_pd isOpen_univ (hξ k).contDiffOn q) (mem_univ x) p r
    have hc3 : pd p (pd q (fun y => ξ y k)) = pd q (pd p (fun y => ξ y k)) :=
      funext fun y => pd_comm isOpen_univ (hξ k).contDiffOn (mem_univ y) p q
    rw [hc1, hc2, hc3]
  have hriem : ∀ a b c d : Fin 4, linRiemann (LinearizedAreaIdentity.pureGauge ξ) a b c d x = 0 := by
    intro a b c d
    rw [linRiemann_formula isOpen_univ hh (mem_univ x) a b c d,
      hpd2 c b d a, hpd2 c a d b, hpd2 d b c a, hpd2 d a c b]
    have e1 := hpd3_comm c b d a
    have e2 := hpd3_comm c a d b
    have e3 : pd c (pd b (pd a (fun y => ξ y d))) x = pd c (pd a (pd b (fun y => ξ y d))) x := by
      rw [show pd b (pd a (fun y => ξ y d)) = pd a (pd b (fun y => ξ y d)) from
        funext fun y => pd_comm isOpen_univ (hξ d).contDiffOn (mem_univ y) b a]
    have e4 : pd d (pd b (pd a (fun y => ξ y c))) x = pd d (pd a (pd b (fun y => ξ y c))) x := by
      rw [show pd b (pd a (fun y => ξ y c)) = pd a (pd b (fun y => ξ y c)) from
        funext fun y => pd_comm isOpen_univ (hξ c).contDiffOn (mem_univ y) b a]
    rw [e1, e2, e3, e4]
    ring
  have hric : ∀ b d : Fin 4, linRicci (LinearizedAreaIdentity.pureGauge ξ) b d x = 0 := fun b d =>
    LinearizedAreaIdentity.linRicci_pureGauge_eq_zero hξ b d x
  have hscal : linScalarCurvature (LinearizedAreaIdentity.pureGauge ξ) x = 0 := by
    unfold linScalarCurvature
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by rw [hric b d, mul_zero]
  have hein : ∀ b d : Fin 4, linEinstein (LinearizedAreaIdentity.pureGauge ξ) b d x = 0 := fun b d => by
    simp [linEinstein, hric b d, hscal]
  exact ⟨hsymm, hriem, hric, hscal, hein⟩

theorem pureGauge_zero_both_sides {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hadm : LinearizedAreaIdentity.AdmissiblePerturbation (LinearizedAreaIdentity.pureGauge ξ)) :
    (∀ x a b, linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x = 0) ∧
    (∀ x a b, linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b) ∧
    (∀ g s, LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s = 0) ∧
    (∀ g s,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s +
        LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s / (4 * G) = 0) ∧
    (∀ (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (f : SchwartzSpace4),
      LinearizedAreaIdentity.AdmissiblePerturbation h →
      LinearizedAreaIdentity.AdmissiblePerturbation
        (fun x => h x + LinearizedAreaIdentity.pureGauge ξ x) ∧
      (∀ x a b, linEinstein (fun y => h y + LinearizedAreaIdentity.pureGauge ξ y) a b x =
        linEinstein h a b x) ∧
      (∀ g s, LinearizedAreaIdentity.areaAccel
          (fun y => h y + LinearizedAreaIdentity.pureGauge ξ y) g s =
        LinearizedAreaIdentity.areaAccel h g s) ∧
      ((∀ g s,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel
              (fun y => h y + LinearizedAreaIdentity.pureGauge ξ y) g s / (4 * G) = 0) ↔
        (∀ g s,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0))) := by
  have hE0 : ∀ x a b, linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x = 0 := fun x a b =>
    (linRiemann_pureGauge_eq_zero hξ x).2.2.2.2 a b
  have hA0 : ∀ g s, LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s = 0 := by
    intro g s
    have h := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hadm g s
    have hz : (fun y : Fin 2 → ℝ =>
        quad (LinearizedAreaIdentity.linRicciMatrix (LinearizedAreaIdentity.pureGauge ξ)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext y
      have hrm : LinearizedAreaIdentity.linRicciMatrix (LinearizedAreaIdentity.pureGauge ξ)
          (LinearizedAreaIdentity.poincareEdgeParam g s y) = 0 := by
        ext a b; exact LinearizedAreaIdentity.linRicci_pureGauge_eq_zero hξ a b _
      rw [hrm]; simp [quad]
    rw [hz, integral_zero] at h
    linarith
  have hS1_0 : ∀ g s,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s +
        LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s / (4 * G) = 0 := by
    intro g s
    rw [(wedgeArakiEntropy_zero_eq_zero m hm g s).2, hA0 g s, zero_div, add_zero]
  have hEin_0 : ∀ x a b, linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hadm 0).mp hS1_0
  refine ⟨hE0, hEin_0, hA0, hS1_0, fun h f hh => ?_⟩
  have hsum_adm := admissible_add hh hadm
  have hE_eq : ∀ x a b,
      linEinstein (fun y => h y + LinearizedAreaIdentity.pureGauge ξ y) a b x =
        linEinstein h a b x := fun x a b => by
    rw [linEinstein_add hh.smooth hadm.smooth a b x, hE0 x a b, add_zero]
  have hA_eq : ∀ g s,
      LinearizedAreaIdentity.areaAccel (fun y => h y + LinearizedAreaIdentity.pureGauge ξ y) g s =
        LinearizedAreaIdentity.areaAccel h g s := fun g s => by
    rw [areaAccel_add hh hadm g s, hA0 g s, add_zero]
  refine ⟨hsum_adm, hE_eq, hA_eq, forall₂_congr fun g s => by rw [hA_eq g s]⟩

theorem pureGauge_compactSupport_nonzero_witness :
    ∃ ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      LinearizedAreaIdentity.AdmissiblePerturbation (LinearizedAreaIdentity.pureGauge ξ) ∧
      (∀ x a b, linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x = 0) ∧
      (∀ g s, LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s = 0) ∧
      (∀ g s,
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos 0 g)) s +
          LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s / (4 * 1) = 0) := by
  obtain ⟨ξ, hξ, hsupp, hne, hconv, _, haraki⟩ :=
    CoherentEntropyAreaEinsteinEquiv.convergentArea_nonzero_pureGauge_true_instance_witness
  have hpg := pureGauge_zero_both_sides one_pos one_pos hξ hconv.admissible
  exact ⟨ξ, hξ, hsupp, hne, hconv.admissible, hpg.1, hpg.2.2.1, fun g s => by
    rw [(wedgeArakiEntropy_zero_eq_zero 1 one_pos g s).2, hpg.2.2.1 g s, zero_div, add_zero]⟩

end PureGaugeControl

section GravitationalWaveVacuumControl

theorem gravitational_wave_vacuum_zero_both_sides {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    LinearizedAreaIdentity.AdmissiblePerturbation LinearizedEinsteinExistence.localizedVacuumGW ∧
    (∀ x μ, lorenzDiv LinearizedEinsteinExistence.localizedVacuumGW μ x = 0) ∧
    (∀ x a b, linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x = 0) ∧
    (∀ x a b, linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b) ∧
    linRiemann LinearizedEinsteinExistence.localizedVacuumGW 2 0 3 0 0 ≠ 0 ∧
    (∀ g s, LinearizedAreaIdentity.areaAccel LinearizedEinsteinExistence.localizedVacuumGW g s = 0) ∧
    (∀ g s,
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s +
        LinearizedAreaIdentity.areaAccel LinearizedEinsteinExistence.localizedVacuumGW g s /
          (4 * G) = 0) := by
  obtain ⟨hadm_ex, hlor, hEinT, hEin0, hRiem⟩ :=
    LinearizedEinsteinExistence.empty_case_localized_vacuum_gw_admissible m hm G
  have hadm := admissible_of_existence hadm_ex
  have hEinT' : ∀ x a b, linEinstein LinearizedEinsteinExistence.localizedVacuumGW a b x =
      8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm 0 x a b :=
    fun x a b => by
      have h1 := hEinT x a b
      rwa [classicalWaveStressEnergy_existence_eq] at h1
  have hS1 :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hadm 0).mpr hEinT'
  have hA0 : ∀ g s,
      LinearizedAreaIdentity.areaAccel LinearizedEinsteinExistence.localizedVacuumGW g s = 0 := by
    intro g s
    have h1 := hS1 g s
    rw [(wedgeArakiEntropy_zero_eq_zero m hm g s).2, zero_add] at h1
    have h4G : (4 * G : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp h1).resolve_right h4G
  exact ⟨hadm, hlor, hEin0, hEinT', hRiem, hA0, hS1⟩

private theorem hasDerivAt_coord_along (x : Fin 4 → ℝ) (a b : Fin 4) :
    HasDerivAt (fun t : ℝ => (x + t • (Pi.single a 1 : Fin 4 → ℝ)) b)
      (if b = a then 1 else 0) 0 := by
  by_cases hba : b = a
  · subst hba
    have hfun : (fun t : ℝ => (x + t • (Pi.single b 1 : Fin 4 → ℝ)) b) = fun t => x b + t := by
      ext t; simp [Pi.single_eq_same]
    rw [hfun, ite_eq_left rfl]
    simpa using (hasDerivAt_const (0 : ℝ) (x b)).fun_add (hasDerivAt_id' (0 : ℝ))
  · have hfun : (fun t : ℝ => (x + t • (Pi.single a 1 : Fin 4 → ℝ)) b) = fun _ => x b := by
      ext t; simp [Pi.single_eq_of_ne hba]
    rw [hfun, ite_eq_right hba]
    exact hasDerivAt_const (0 : ℝ) (x b)

private theorem pd_eq_deriv_along {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} {v : ℝ}
    (c : Fin 4) (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • Pi.single c 1)) v 0) :
    pd c f x = v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single c (1 : ℝ)) (Pi.single c 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ)))
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • Pi.single c 1)) (pd c f x) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single c (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hf.hasFDerivAt
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique hd

theorem ttPlaneWave_aligned_and_decay_control :
    let hAligned := alignedTTPlaneWave Real.cos (fun _ => 0)
    let hStd := ttPlaneWave Real.cos (fun _ => 0)
    (∀ x a b, linEinstein hAligned a b x = 0) ∧
    (∀ x, hAligned x 2 2 + hAligned x 3 3 = 0) ∧
    (∀ s, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea hAligned (0, 1) s = 0 ∧
      LinearizedAreaIdentity.areaAccel hAligned (0, 1) s = 0) ∧
    linRiemann hAligned 2 0 2 0 0 ≠ 0 ∧
    (∀ x a b, linEinstein hStd a b x = 0) ∧
    ¬ LinearizedAreaIdentity.AdmissiblePerturbation hStd := by
  intro hAligned hStd
  have hph : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 0 - y 1) :=
    (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.sub
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have hcos_cd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Real.cos (y 0 - y 1)) :=
    Real.contDiff_cos.comp hph
  have hA_smooth : Smooth Set.univ hAligned := fun a b => by
    have heq : (fun x => hAligned x a b) = fun x =>
        Real.cos (x 0 - x 1) * alignedPlusPol a b := by
      ext x; simp [hAligned, alignedTTPlaneWave]
    rw [heq]
    exact (hcos_cd.mul contDiff_const).contDiffOn
  have hA_symm : ∀ x, (hAligned x)ᵀ = hAligned x := fun x => by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
  have hpd_cos : ∀ (e : Fin 4) (x : Fin 4 → ℝ),
      pd e (fun y : Fin 4 → ℝ => Real.cos (y 0 - y 1)) x =
        (if e = 0 then -1 else if e = 1 then 1 else 0) * Real.sin (x 0 - x 1) := by
    intro e x
    refine pd_eq_deriv_along e (hcos_cd.differentiable (by simp) x) ?_
    have hd := ((hasDerivAt_coord_along x e 0).sub (hasDerivAt_coord_along x e 1)).cos
    refine hd.congr_deriv ?_
    fin_cases e <;> simp
  have hpd2_cos : ∀ (a b : Fin 4) (x : Fin 4 → ℝ),
      pd a (pd b (fun y : Fin 4 → ℝ => Real.cos (y 0 - y 1))) x =
        -(if a = 0 then 1 else if a = 1 then -1 else 0) *
          (if b = 0 then 1 else if b = 1 then -1 else 0) * Real.cos (x 0 - x 1) := by
    intro a b x
    have h1 : pd b (fun y : Fin 4 → ℝ => Real.cos (y 0 - y 1)) = fun y =>
        (if b = 0 then -1 else if b = 1 then 1 else 0) * Real.sin (y 0 - y 1) :=
      funext (hpd_cos b)
    have hsin_cd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Real.sin (y 0 - y 1)) :=
      Real.contDiff_sin.comp hph
    rw [h1, pd_const_mul _ (hsin_cd.differentiable (by simp) x)]
    have hps : pd a (fun y : Fin 4 → ℝ => Real.sin (y 0 - y 1)) x =
        (if a = 0 then 1 else if a = 1 then -1 else 0) * Real.cos (x 0 - x 1) := by
      refine pd_eq_deriv_along a (hsin_cd.differentiable (by simp) x) ?_
      have hd := ((hasDerivAt_coord_along x a 0).sub (hasDerivAt_coord_along x a 1)).sin
      refine hd.congr_deriv ?_
      fin_cases a <;> simp
    rw [hps]
    fin_cases a <;> fin_cases b <;> simp
  have hA_tr : ∀ x, metricTraceFlat hAligned x = 0 := fun x => by
    rw [metricTraceFlat_eq_diag]
    simp [Fin.sum_univ_four, hAligned, alignedTTPlaneWave, alignedPlusPol, minkowskiMat, minkowskiDiag]
  have hA_lor : ∀ x μ, lorenzDiv hAligned μ x = 0 := fun x μ => by
    rw [lorenzDiv_eq_h_sub_trace isOpen_univ hA_smooth (mem_univ x) μ]
    have htr0 : pd μ (metricTraceFlat hAligned) x = 0 := by
      rw [show metricTraceFlat hAligned = fun _ => 0 from funext hA_tr, pd_const]
    rw [htr0, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (fun y => hAligned y a μ) = fun y => alignedPlusPol a μ * Real.cos (y 0 - y 1) := by
      ext y; simp [hAligned, alignedTTPlaneWave, mul_comm]
    rw [h1, pd_const_mul _ (hcos_cd.differentiable (by simp) x), hpd_cos a x]
    fin_cases a <;> fin_cases μ <;> simp [alignedPlusPol]
  have hA_box : ∀ b d x, flatDalembertian (fun y => hAligned y b d) x = 0 := fun b d x => by
    unfold flatDalembertian
    have h1 : (fun y => hAligned y b d) = fun y => alignedPlusPol b d * Real.cos (y 0 - y 1) := by
      ext y; simp [hAligned, alignedTTPlaneWave, mul_comm]
    have hpd2 : ∀ a, pd a (pd a (fun y => hAligned y b d)) x =
        alignedPlusPol b d * pd a (pd a (fun y => Real.cos (y 0 - y 1))) x := fun a => by
      have ha : pd a (fun y => hAligned y b d) =
          fun y => alignedPlusPol b d * pd a (fun z => Real.cos (z 0 - z 1)) y := by
        ext y; rw [h1]; exact pd_const_mul _ (hcos_cd.differentiable (by simp) y) a
      rw [ha, pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ hcos_cd.contDiffOn a) (mem_univ x))]
    simp only [hpd2, hpd2_cos, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
    norm_num
  have hA_ein : ∀ x b d, linEinstein hAligned b d x = 0 := fun x b d => by
    have hric : ∀ u v, linRicci hAligned u v x = 0 := fun u v => by
      rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hA_smooth (fun y _ => hA_symm y)
        (mem_univ x) u v, hA_box u v x,
        show lorenzDiv hAligned v = fun _ => 0 from funext fun y => hA_lor y v,
        show lorenzDiv hAligned u = fun _ => 0 from funext fun y => hA_lor y u,
        pd_const, pd_const]
      ring
    simp [linEinstein, linScalarCurvature, hric]
  have hA_2233 : ∀ x, hAligned x 2 2 + hAligned x 3 3 = 0 := fun x => by
    simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
  have hA_area : ∀ s, CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea hAligned (0, 1) s = 0 ∧
      LinearizedAreaIdentity.areaAccel hAligned (0, 1) s = 0 := by
    intro s
    constructor
    · unfold CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
        LinearizedAreaIdentity.firstOrderArea
      simp only [pullbackPerturbation_one, hA_2233, integral_zero, mul_zero]
    · unfold LinearizedAreaIdentity.areaAccel
      simp only [pullbackPerturbation_one, hA_2233]
      have hd : deriv (deriv (fun _ : ℝ => (0 : ℝ))) s = 0 := by
        rw [deriv_const', deriv_const]
      simp only [hd, integral_zero, mul_zero]
  have hA_riem : linRiemann hAligned 2 0 2 0 0 ≠ 0 := by
    have hz0 : ∀ a b μ, pd a (pd b (fun y => hAligned y 0 μ)) 0 = 0 := fun a b μ => by
      have : (fun y => hAligned y 0 μ) = fun _ => 0 := by
        ext y; fin_cases μ <;> simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
      rw [this, show pd b (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 from
        funext fun _ => pd_const 0 b, pd_const]
    have hz0' : ∀ a b μ, pd a (pd b (fun y => hAligned y μ 0)) 0 = 0 := fun a b μ => by
      have : (fun y => hAligned y μ 0) = fun _ => 0 := by
        ext y; fin_cases μ <;> simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
      rw [this, show pd b (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 from
        funext fun _ => pd_const 0 b, pd_const]
    rw [linRiemann_formula isOpen_univ hA_smooth (mem_univ 0) 2 0 2 0, hz0, hz0, hz0']
    have h22 : (fun y => hAligned y 2 2) = fun y => Real.cos (y 0 - y 1) := by
      ext y; simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
    rw [h22, hpd2_cos 0 0 0]
    simp [minkowskiMat, minkowskiDiag]
  have hStd_ein : ∀ x b d, linEinstein hStd b d x = 0 := fun x b d => by
    have h1 := hasDerivAt_einsteinMatrix_perturbed isOpen_univ
      (smooth_ttPlaneWave (fPlus := Real.cos) (fCross := fun _ => 0) Real.contDiff_cos contDiff_const)
      (fun y _ => ttPlaneWave_symm Real.cos (fun _ => 0) y) (mem_univ x) b d
    have h2 := (ttPlaneWave_linearized_vacuum_einstein (fPlus := Real.cos) (fCross := fun _ => 0)
      Real.contDiff_cos contDiff_const x b d).2
    exact h1.unique h2
  have hStd_not_adm : ¬ LinearizedAreaIdentity.AdmissiblePerturbation hStd := by
    intro hadm
    have hnot :=
      (LinearizedEinsteinExistence.empty_case_round4_ttPlaneWave_unit_witness).2.2.2.2
    exact hnot ⟨hadm.smooth, hadm.symm, hadm.plane_deriv_decay,
      hadm.ricci_null_hyperplane_integrable⟩
  exact ⟨hA_ein, hA_2233, hA_area, hA_riem, hStd_ein, hStd_not_adm⟩

end GravitationalWaveVacuumControl

section WrongCouplingControl

theorem wrong_coupling_breaks_statement_one {m G c : ℝ}
    (hm : 0 < m) (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f : SchwartzSpace4)
    (hTne : ∃ x₀ : MinkowskiSpace,
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ ≠ 0)
    (heq : ∀ x a b, linEinstein h a b x =
      c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) :
    ∃ (g : PoincareCover) (s : ℝ),
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h8 :=
    (CoherentEntropyAreaEinsteinEquiv.coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh f).mp hall
  obtain ⟨x₀, hx₀⟩ := hTne
  apply hx₀
  ext a b
  have h1 := (heq x₀ a b).symm.trans (h8 x₀ a b)
  have hdiff : (c - 8 * Real.pi * G) *
      ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ a b = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc)

theorem wrong_coupling_unconditional_witness {m G c : ℝ}
    (hm : 0 < m) (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G) :
    ∃ (f : SchwartzSpace4) (h' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f ≠ 0 ∧
      (∃ x, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h' ∧
      (∀ x a b, linEinstein h' a b x =
        c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
          LinearizedAreaIdentity.areaAccel h' g s / (4 * G) ≠ 0) := by
  obtain ⟨f, h, hf_ne, hwave, hT00, hadm_ex, _, hEin, _, _⟩ :=
    LinearizedEinsteinExistence.exists_nonzero_wave_admissible_einstein_solution m hm G hG
  rw [classicalWave_existence_eq] at hwave
  rw [classicalWaveStressEnergy_existence_eq] at hT00 hEin
  have hadm := admissible_of_existence hadm_ex
  let h' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun x => (c / (8 * Real.pi * G)) • h x
  have hadm' : LinearizedAreaIdentity.AdmissiblePerturbation h' :=
    admissible_smul (c / (8 * Real.pi * G)) hadm
  have h8ne : 8 * Real.pi * G ≠ 0 := by positivity
  have hEin' : ∀ x a b, linEinstein h' a b x =
      c * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b := fun x a b => by
    rw [linEinstein_smul (c / (8 * Real.pi * G)) hadm.smooth a b x, hEin x a b]
    field_simp [h8ne]
  have hTne : ∃ x₀, ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hT00
    refine ⟨x₀, fun h0 => ?_⟩
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.zero_apply] at h00
    linarith
  exact ⟨f, h', hf_ne, hwave, hT00, hadm', hEin',
    wrong_coupling_breaks_statement_one hm hG hc hadm' f hTne hEin'⟩

end WrongCouplingControl

section UncutWavesControl

private theorem poincarePositionEquiv_mul (g₁ g₂ : PoincareCover) (x : Position) :
    FreeScalarLocalAlgebras.poincarePositionEquiv (g₁ * g₂) x =
      FreeScalarLocalAlgebras.poincarePositionEquiv g₁
        (FreeScalarLocalAlgebras.poincarePositionEquiv g₂ x) := by
  apply WithLp.ofLp_injective 2
  change (sl2c_to_lorentz (g₁.2 * g₂.2)).val.mulVec (WithLp.ofLp x) +
      (g₁.1 + lorentzAction (sl2c_to_lorentz g₁.2) g₂.1) =
    (sl2c_to_lorentz g₁.2).val.mulVec
      ((sl2c_to_lorentz g₂.2).val.mulVec (WithLp.ofLp x) + g₂.1) + g₁.1
  rw [map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  unfold lorentzAction
  abel

private theorem poincarePositionEquiv_one (x : Position) :
    FreeScalarLocalAlgebras.poincarePositionEquiv 1 x = x := by
  apply WithLp.ofLp_injective 2
  change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (WithLp.ofLp x) + 0 = WithLp.ofLp x
  rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, add_zero]

private theorem poincarePositionEquiv_inv_eq_symm (g : PoincareCover) (x : Position) :
    FreeScalarLocalAlgebras.poincarePositionEquiv g⁻¹ x =
      (FreeScalarLocalAlgebras.poincarePositionEquiv g).symm x := by
  apply (FreeScalarLocalAlgebras.poincarePositionEquiv g).injective
  rw [← poincarePositionEquiv_mul, mul_inv_cancel, poincarePositionEquiv_one,
    Equiv.apply_symm_apply]

private theorem poincareActOnRegion_mul (g₁ g₂ : PoincareCover) (O : Set MinkowskiSpace) :
    poincareActOnRegion (g₁ * g₂) O = poincareActOnRegion g₁ (poincareActOnRegion g₂ O) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(sl2c_to_lorentz g₂.2).val.mulVec y + g₂.1, ⟨y, hy, rfl⟩, ?_⟩
    change (sl2c_to_lorentz g₁.2).val.mulVec ((sl2c_to_lorentz g₂.2).val.mulVec y + g₂.1) + g₁.1 =
      (sl2c_to_lorentz (g₁.2 * g₂.2)).val.mulVec y +
        (g₁.1 + lorentzAction (sl2c_to_lorentz g₁.2) g₂.1)
    rw [map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    unfold lorentzAction
    abel
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    change (sl2c_to_lorentz (g₁.2 * g₂.2)).val.mulVec y +
        (g₁.1 + lorentzAction (sl2c_to_lorentz g₁.2) g₂.1) =
      (sl2c_to_lorentz g₁.2).val.mulVec ((sl2c_to_lorentz g₂.2).val.mulVec y + g₂.1) + g₁.1
    rw [map_mul, RestrictedLorentzGroup.mul_val, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    unfold lorentzAction
    abel

private theorem poincareShiftedWedgeVN_eq_poincareWedgeVN (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    poincareShiftedWedgeVN m hm g s =
      CutWedgeRelativeEntropy.poincareWedgeVN m hm (g * ts) := by
  intro ts
  unfold poincareShiftedWedgeVN CutWedgeRelativeEntropy.poincareWedgeVN poincareShiftedWedge
  have hs_vec : s • LinearizedAreaIdentity.stdNullVec = ![s, s, 0, 0] := by
    ext i; fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
  rw [hs_vec, shiftedRindlerWedge_eq_poincareAct, poincareActOnRegion_mul]

private theorem poincareShiftedWedgeVN_eq_conj (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (O : Set MinkowskiSpace) :
    bicommutantVN (regionAlgebra m hm (poincareActOnRegion g O)) =
      conjVonNeumannAlgebra (FreeScalarLocalAlgebras.poincareFockEquiv m hm g)
        (bicommutantVN (regionAlgebra m hm O)) := by
  let V := FreeScalarLocalAlgebras.poincareFockEquiv m hm g
  have hreg : (regionAlgebra m hm (poincareActOnRegion g O) :
      Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) =
      V.conjStarAlgEquiv '' (regionAlgebra m hm O :
        Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
    have hcov := FreeScalarLocalAlgebras.covariance m hm g (WithLp.ofLp ⁻¹' O)
    rw [FreeScalarVacuumAlgebraNet.poincareRegion_preimage] at hcov
    exact (congrArg (fun S : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) =>
      (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))) hcov).symm
  have hcent (S : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :
      V.conjStarAlgEquiv '' Set.centralizer S = Set.centralizer (V.conjStarAlgEquiv '' S) := by
    ext T
    constructor
    · rintro ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, ha b hb]
    · intro hT
      refine ⟨V.conjStarAlgEquiv.symm T, ?_, V.conjStarAlgEquiv.apply_symm_apply T⟩
      intro b hb
      have h1 := hT (V.conjStarAlgEquiv b) ⟨b, hb, rfl⟩
      have h2 := congrArg V.conjStarAlgEquiv.symm h1
      simpa only [map_mul, StarAlgEquiv.symm_apply_apply] using h2
  ext A
  change A ∈
      Set.centralizer (Set.centralizer (regionAlgebra m hm (poincareActOnRegion g O) : Set _)) ↔
    A ∈ V.conjStarAlgEquiv ''
      Set.centralizer (Set.centralizer (regionAlgebra m hm O : Set _))
  rw [hreg, ← hcent, ← hcent]

private theorem poincareFockEquiv_wedgeWeylState_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    FreeScalarLocalAlgebras.poincareFockEquiv m hm g
        (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) =
      wedgeWeylState m hm f := by
  change secondQuantization (OneParticleSpace m hm) (FockAntiunitary.poincareOneParticle m hm g)
      (wedgeWeylState m hm (poincareActTestFn g⁻¹ f)) = wedgeWeylState m hm f
  rw [wedgeWeylState_eq_expVec, wedgeWeylState_eq_expVec, map_smul,
    PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl.secondQuantization_expVec, map_smul,
    FockAntiunitary.poincareOneParticle_restriction, poincareActTestFn_act_inv]
  have hnorm : ‖massShellRestriction m hm (poincareActTestFn g⁻¹ f)‖ =
      ‖massShellRestriction m hm f‖ := by
    rw [← FockAntiunitary.poincareOneParticle_restriction,
      (FockAntiunitary.poincareOneParticle m hm g⁻¹).norm_map]
  rw [hnorm]

private theorem support_poincareActTestFn_inv_subset (g : PoincareCover)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hf : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' poincareActOnRegion g O) :
    Function.support (poincareActTestFn g⁻¹ f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
  intro x hx
  rw [FreeScalarLocalAlgebras.support_poincareActTestFn] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hmem := hf hy
  rw [← FreeScalarVacuumAlgebraNet.poincareRegion_preimage] at hmem
  rcases hmem with ⟨z, hz, hyz⟩
  rw [poincarePositionEquiv_inv_eq_symm, ← hyz, Equiv.symm_apply_apply]
  exact hz

theorem uncut_waves_araki_entropy_flat_ambiguity {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : Position → ℝ) ∧
      massShellRestriction m hm f ≠ 0 ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∀ g s, LinearizedAreaIdentity.areaAccel h g s = 0) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareShiftedWedge g b →
        ∃ D : ℝ → ℝ,
          (∀ s ≤ b,
            0 ≤ D s ∧
            D s = CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s ∧
            (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s ∧
              S.phi = vacuum (OneParticleSpace m hm) ∧
              S.psi = wedgeWeylState m hm f) ∧
            (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s →
              S.phi = vacuum (OneParticleSpace m hm) →
              S.psi = wedgeWeylState m hm f →
              arakiRelativeEntropy S = ENNReal.ofReal (D s))) ∧
          (∀ s : ℝ, deriv (deriv D) s + LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
          (∀ s < b,
            deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
              LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0)) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareOppositeWedge g b →
        (∀ s ≥ b,
          CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s = 0 ∧
          (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s ∧
            S.phi = vacuum (OneParticleSpace m hm) ∧
            S.psi = wedgeWeylState m hm f) ∧
          (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s →
            S.phi = vacuum (OneParticleSpace m hm) →
            S.psi = wedgeWeylState m hm f →
            arakiRelativeEntropy S = 0)) ∧
        (∀ s > b,
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0)) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareShiftedWedge g b) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareOppositeWedge g b) ∧
      (∃ x a b,
        linEinstein h a b x ≠
          8 * Real.pi * G * ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b) := by
  intro h
  obtain ⟨f, _, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting m hm
  have hfne : massShellRestriction m hm f ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hfn_ne : massShellRestrictionFn m hm f ≠ 0 := by
    intro h0
    apply hfne
    apply Lp.ext
    filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)] with p hp h0p
    change ((massShellRestrictionFn_memLp m hm f).toLp _ : Lp ℂ 2 (massShellMeasure m hm)) p =
      (0 : Lp ℂ 2 (massShellMeasure m hm)) p
    rw [hp, h0p, h0]
  have harea0 : ∀ g s, LinearizedAreaIdentity.areaAccel h g s = 0 := areaAccel_zero
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : Position)
  let L : ℝ := max Rf 0 + 2
  have hcoord_f : ∀ x ∈ Function.support (f : Position → ℝ), ∀ j : Fin 4, |x j| ≤ L := by
    intro x hx j
    have hball := hRf (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) x j).trans hball
    simpa only [Real.norm_eq_abs] using h1.trans (by dsimp [L]; linarith [le_max_left Rf 0])
  refine ⟨f, hsf, hfne, admissible_zero, harea0, ?_, ?_, ?_, ?_, ?_⟩
  · intro g b hfb
    let f' : SchwartzSpace4 := poincareActTestFn g⁻¹ f
    have hsb_vec : ∀ s : ℝ, s • LinearizedAreaIdentity.stdNullVec = ![s, s, 0, 0] := fun s => by
      ext i; fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
    have hf'Wb : Function.support (f' : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![b, b, 0, 0] := by
      have hsub := support_poincareActTestFn_inv_subset g
        (shiftedRindlerWedge (b • LinearizedAreaIdentity.stdNullVec)) f hfb
      simpa only [hsb_vec b] using hsub
    let E_null : ℝ := 4 * Real.pi ^ 2 *
      ∫ p : Momentum, (onShellEnergy m hm p + p 0) * ‖massShellRestrictionFn m hm f' p‖ ^ 2
        ∂(massShellMeasure m hm)
    let D_null : ℝ → ℝ := fun s => wedgeCoherentModularEnergy m hm f' - s * E_null
    obtain ⟨hrel, _, hD1, hD2⟩ := null_shift_wedge_relative_entropy_derivatives m hm f' hf'Wb
    have hD_match : ∀ s ≤ b,
        0 ≤ D_null s ∧
        D_null s = CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s ∧
        (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s ∧
          S.phi = vacuum (OneParticleSpace m hm) ∧
          S.psi = wedgeWeylState m hm f) ∧
        (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s →
          S.phi = vacuum (OneParticleSpace m hm) →
          S.psi = wedgeWeylState m hm f →
          arakiRelativeEntropy S = ENNReal.ofReal (D_null s)) := by
      intro s hsb
      obtain ⟨hfs, hval, hnn⟩ := hrel s hsb
      let S_std := shiftedWedgeWeylRelativeData m hm ![s, s, 0, 0] f' hfs
      let V := FreeScalarLocalAlgebras.poincareFockEquiv m hm g
      let S_conj := conjRelativeData V S_std
      have hM_eq : S_conj.M = poincareShiftedWedgeVN m hm g s := by
        change conjVonNeumannAlgebra V (shiftedWedgeVN m hm ![s, s, 0, 0]) =
          bicommutantVN (regionAlgebra m hm
            (poincareActOnRegion g (shiftedRindlerWedge (s • LinearizedAreaIdentity.stdNullVec))))
        rw [hsb_vec s]
        exact (poincareShiftedWedgeVN_eq_conj m hm g (shiftedRindlerWedge ![s, s, 0, 0])).symm
      have hphi_eq : S_conj.phi = vacuum (OneParticleSpace m hm) :=
        poincareFockEquiv_vacuum m hm g
      have hpsi_eq : S_conj.psi = wedgeWeylState m hm f :=
        poincareFockEquiv_wedgeWeylState_inv m hm g f
      have hallS : ∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s →
          S.phi = vacuum (OneParticleSpace m hm) →
          S.psi = wedgeWeylState m hm f →
          arakiRelativeEntropy S = ENNReal.ofReal (D_null s) := fun S hSM hSphi hSpsi => by
        rw [arakiRelativeEntropy_eq_of_same_data (hSM.trans hM_eq.symm)
          (hSphi.trans hphi_eq.symm) (hSpsi.trans hpsi_eq.symm),
          arakiRelativeEntropy_conjRelativeData V S_std, hval]
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      have hcut_eq : arakiRelativeEntropy
          (CutWedgeRelativeEntropy.poincareWedgeCutRelativeData m hm (g * ts) f) =
          ENNReal.ofReal (D_null s) :=
        hallS _ (poincareShiftedWedgeVN_eq_poincareWedgeVN m hm g s).symm rfl rfl
      have hDw : D_null s = CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s := by
        unfold CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy
        dsimp only
        rw [hcut_eq, ENNReal.toReal_ofReal hnn]
      exact ⟨hnn, hDw, ⟨S_conj, hM_eq, hphi_eq, hpsi_eq⟩, hallS⟩
    have hD_dd0 : ∀ s : ℝ, deriv (deriv D_null) s = 0 := fun s => by
      have hd1 : deriv D_null = fun _ => -E_null := funext fun u => (hD1 u).deriv
      rw [hd1, (hD2 s).deriv]
    refine ⟨D_null, hD_match, fun s => by rw [hD_dd0 s, harea0 g s, zero_div, add_zero], fun s hsb => ?_⟩
    have hev : CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g =ᶠ[𝓝 s] D_null := by
      filter_upwards [Iio_mem_nhds hsb] with τ hτ
      exact (hD_match τ hτ.le).2.1.symm
    have hev1 : deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g) =ᶠ[𝓝 s]
        deriv D_null := hev.deriv
    rw [hev1.deriv_eq, hD_dd0 s, harea0 g s, zero_div, add_zero]
  · intro g b hfb
    have hsb_vec : ∀ u : ℝ, u • LinearizedAreaIdentity.stdNullVec = ![u, u, 0, 0] := fun u => by
      ext i; fin_cases i <;> simp [LinearizedAreaIdentity.stdNullVec]
    have hopp_all : ∀ s ≥ b,
        CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s = 0 ∧
        (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s ∧
          S.phi = vacuum (OneParticleSpace m hm) ∧
          S.psi = wedgeWeylState m hm f) ∧
        (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s →
          S.phi = vacuum (OneParticleSpace m hm) →
          S.psi = wedgeWeylState m hm f →
          arakiRelativeEntropy S = 0) := by
      intro s hsb
      have hleft_mono : CutWedgeRelativeEntropy.shiftedLeftRindlerWedge
            (b • LinearizedAreaIdentity.stdNullVec) ⊆
          CutWedgeRelativeEntropy.shiftedLeftRindlerWedge
            (s • LinearizedAreaIdentity.stdNullVec) := by
        intro x hx
        rw [hsb_vec b] at hx
        rw [hsb_vec s]
        change |x 0 - b| < -(x 1 - b) at hx
        change |x 0 - s| < -(x 1 - s)
        rw [abs_lt] at hx ⊢
        constructor <;> linarith
      have hleft_eq : CutWedgeRelativeEntropy.shiftedLeftRindlerWedge
            (s • LinearizedAreaIdentity.stdNullVec) =
          poincareActOnRegion (s • LinearizedAreaIdentity.stdNullVec, 1) leftRindlerWedge := by
        ext x
        constructor
        · intro hx
          refine ⟨x - s • LinearizedAreaIdentity.stdNullVec, hx, ?_⟩
          change (sl2c_to_lorentz (1 : SL2C)).val.mulVec
            (x - s • LinearizedAreaIdentity.stdNullVec) + s • LinearizedAreaIdentity.stdNullVec = x
          rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
        · rintro ⟨y, hy, rfl⟩
          change |((sl2c_to_lorentz (1 : SL2C)).val.mulVec y +
              s • LinearizedAreaIdentity.stdNullVec) 0 -
              (s • LinearizedAreaIdentity.stdNullVec) 0| <
            -(((sl2c_to_lorentz (1 : SL2C)).val.mulVec y +
              s • LinearizedAreaIdentity.stdNullVec) 1 -
              (s • LinearizedAreaIdentity.stdNullVec) 1)
          rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
          simpa [leftRindlerWedge] using hy
      let shift : PoincareCover := (![s, s, 0, 0], 1)
      let gs : PoincareCover := g * shift
      have hopp_sub : Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareActOnRegion gs leftRindlerWedge := by
        refine hfb.trans (Set.preimage_mono ?_)
        rw [poincareOppositeWedge]
        dsimp only [gs]
        rw [poincareActOnRegion_mul]
        dsimp only [shift]
        rw [← hsb_vec s, ← hleft_eq]
        exact Set.image_mono hleft_mono
      let f'' : SchwartzSpace4 := poincareActTestFn gs⁻¹ f
      have hf''L : Function.support (f'' : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge :=
        support_poincareActTestFn_inv_subset gs leftRindlerWedge f hopp_sub
      have hf''L0 : Function.support (f'' : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' CutWedgeRelativeEntropy.shiftedLeftRindlerWedge 0 := by
        have h0 : CutWedgeRelativeEntropy.shiftedLeftRindlerWedge 0 = leftRindlerWedge := by
          ext x; simp [CutWedgeRelativeEntropy.shiftedLeftRindlerWedge, leftRindlerWedge]
        rwa [h0]
      have haraki0 : arakiRelativeEntropy
          (CutWedgeRelativeEntropy.shiftedWedgeCutRelativeData m hm 0 f'') = 0 :=
        (CutWedgeRelativeEntropy.cut_wedge_supp_left_eq_zero m hm 0 f'' hf''L0).1
      let V := FreeScalarLocalAlgebras.poincareFockEquiv m hm gs
      let S_std := CutWedgeRelativeEntropy.shiftedWedgeCutRelativeData m hm 0 f''
      let S_conj := conjRelativeData V S_std
      have hM_eq : S_conj.M = poincareShiftedWedgeVN m hm g s := by
        have hw0 : shiftedWedgeVN m hm 0 = bicommutantVN (regionAlgebra m hm rightRindlerWedge) := by
          unfold shiftedWedgeVN
          rw [shiftedRindlerWedge_zero]
        change conjVonNeumannAlgebra V (shiftedWedgeVN m hm 0) = _
        rw [hw0, poincareShiftedWedgeVN_eq_poincareWedgeVN m hm g s]
        unfold CutWedgeRelativeEntropy.poincareWedgeVN
        exact (poincareShiftedWedgeVN_eq_conj m hm gs rightRindlerWedge).symm
      have hphi_eq : S_conj.phi = vacuum (OneParticleSpace m hm) :=
        poincareFockEquiv_vacuum m hm gs
      have hpsi_eq : S_conj.psi = wedgeWeylState m hm f :=
        poincareFockEquiv_wedgeWeylState_inv m hm gs f
      have hallS : ∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
          S.M = poincareShiftedWedgeVN m hm g s →
          S.phi = vacuum (OneParticleSpace m hm) →
          S.psi = wedgeWeylState m hm f →
          arakiRelativeEntropy S = 0 := fun S hSM hSphi hSpsi => by
        rw [arakiRelativeEntropy_eq_of_same_data (hSM.trans hM_eq.symm)
          (hSphi.trans hphi_eq.symm) (hSpsi.trans hpsi_eq.symm),
          arakiRelativeEntropy_conjRelativeData V S_std, haraki0]
      have hw0 : CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s = 0 := by
        unfold CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy
        dsimp only
        rw [hallS _ (poincareShiftedWedgeVN_eq_poincareWedgeVN m hm g s).symm rfl rfl,
          ENNReal.toReal_zero]
      exact ⟨hw0, ⟨S_conj, hM_eq, hphi_eq, hpsi_eq⟩, hallS⟩
    refine ⟨hopp_all, fun s hsb => ?_⟩
    have hev : CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hsb] with τ hτ
      exact (hopp_all τ hτ.le).1
    have hev1 : deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g) =ᶠ[𝓝 s]
        deriv (fun _ : ℝ => (0 : ℝ)) := hev.deriv
    rw [hev1.deriv_eq, deriv_const', deriv_const, harea0 g s, zero_div, add_zero]
  · refine ⟨(![0, -(3 * L), 0, 0], 1), 0, fun x hx => ?_⟩
    have h0 := hcoord_f x hx 0
    have h1 := hcoord_f x hx 1
    change WithLp.ofLp x ∈ poincareActOnRegion (![0, -(3 * L), 0, 0], 1)
      (shiftedRindlerWedge ((0 : ℝ) • LinearizedAreaIdentity.stdNullVec))
    rw [zero_smul, shiftedRindlerWedge_zero, ← shiftedRindlerWedge_eq_poincareAct]
    change |x 0 - 0| < x 1 - -(3 * L)
    have h1lo := (abs_le.mp h1).1
    have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_right Rf 0]
    rw [sub_zero]; linarith
  · refine ⟨(![0, 3 * L, 0, 0], 1), 0, fun x hx => ?_⟩
    have h0 := hcoord_f x hx 0
    have h1 := hcoord_f x hx 1
    refine ⟨WithLp.ofLp x - ![0, 3 * L, 0, 0], ?_, ?_⟩
    · change |(x 0 - 0) - ((0 : ℝ) • LinearizedAreaIdentity.stdNullVec) 0| <
        -((x 1 - 3 * L) - ((0 : ℝ) • LinearizedAreaIdentity.stdNullVec) 1)
      have h1hi := (abs_le.mp h1).2
      have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_right Rf 0]
      simp only [zero_smul, Pi.zero_apply, sub_zero]
      linarith
    · change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (WithLp.ofLp x - ![0, 3 * L, 0, 0]) +
        ![0, 3 * L, 0, 0] = WithLp.ofLp x
      rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
  · obtain ⟨_, ⟨x₀, hT00⟩, _, _⟩ :=
      LinearizedEinsteinExistence.gravitySolution_nonzero_of_onshell_nonzero m hm G hG f hfn_ne
    rw [classicalWaveStressEnergy_existence_eq] at hT00
    refine ⟨x₀, 0, 0, ?_⟩
    rw [linEinstein_zero]
    have hpos : 0 < 8 * Real.pi * G *
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ 0 0 :=
      mul_pos (by positivity) hT00
    exact hpos.ne

end UncutWavesControl

assert_no_sorry improvementTerm_symm_and_conserved
assert_no_sorry improvedScalarStress_symm_and_conserved
assert_no_sorry linEinstein_conformalPerturb
assert_no_sorry conformalPerturb_classicalWave_sq_admissible
assert_no_sorry conformalPerturb_area_and_accel
assert_no_sorry wald_corrected_plane_identity
assert_no_sorry improved_tensor_plane_discrepancy
assert_no_sorry improved_tensor_plain_area_equivalence_fails_unconditional
assert_no_sorry wald_entropy_shift_pointwise_and_equiv
assert_no_sorry wald_entropy_shift_nonzero_witness
assert_no_sorry linRiemann_pureGauge_eq_zero
assert_no_sorry pureGauge_zero_both_sides
assert_no_sorry pureGauge_compactSupport_nonzero_witness
assert_no_sorry gravitational_wave_vacuum_zero_both_sides
assert_no_sorry ttPlaneWave_aligned_and_decay_control
assert_no_sorry wrong_coupling_breaks_statement_one
assert_no_sorry wrong_coupling_unconditional_witness
assert_no_sorry uncut_waves_araki_entropy_flat_ambiguity

assert_pure_kernel improvementTerm
assert_pure_kernel improvedScalarStress
assert_pure_kernel conformalPerturb
assert_pure_kernel waldCorrection
assert_pure_kernel waldCorrectionAccel
assert_pure_kernel alignedPlusPol
assert_pure_kernel alignedCrossPol
assert_pure_kernel alignedTTPlaneWave
assert_pure_kernel poincareShiftedWedge
assert_pure_kernel poincareOppositeWedge
assert_pure_kernel poincareShiftedWedgeVN

assert_pure_kernel improvementTerm_symm_and_conserved
assert_pure_kernel improvedScalarStress_symm_and_conserved
assert_pure_kernel linEinstein_conformalPerturb
assert_pure_kernel conformalPerturb_classicalWave_sq_admissible
assert_pure_kernel conformalPerturb_area_and_accel
assert_pure_kernel wald_corrected_plane_identity
assert_pure_kernel improved_tensor_plane_discrepancy
assert_pure_kernel improved_tensor_plain_area_equivalence_fails_unconditional
assert_pure_kernel wald_entropy_shift_pointwise_and_equiv
assert_pure_kernel wald_entropy_shift_nonzero_witness
assert_pure_kernel linRiemann_pureGauge_eq_zero
assert_pure_kernel pureGauge_zero_both_sides
assert_pure_kernel pureGauge_compactSupport_nonzero_witness
assert_pure_kernel gravitational_wave_vacuum_zero_both_sides
assert_pure_kernel ttPlaneWave_aligned_and_decay_control
assert_pure_kernel wrong_coupling_breaks_statement_one
assert_pure_kernel wrong_coupling_unconditional_witness
assert_pure_kernel uncut_waves_araki_entropy_flat_ambiguity

assert_statement_coupled improvementTerm_symm_and_conserved
  [improvementTerm, PlanesToLinearizedEinstein.flatDiv]
assert_statement_coupled improvedScalarStress_symm_and_conserved
  [improvedScalarStress, PlanesToLinearizedEinstein.flatDiv, flatDalembertian]
assert_statement_coupled linEinstein_conformalPerturb
  [conformalPerturb, linRicci, linScalarCurvature, linEinstein, flatDalembertian]
assert_statement_coupled conformalPerturb_classicalWave_sq_admissible
  [LinearizedAreaIdentity.AdmissiblePerturbation, conformalPerturb,
    ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled conformalPerturb_area_and_accel
  [conformalPerturb, linEinstein, improvementTerm,
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea,
    LinearizedAreaIdentity.areaAccel, waldCorrection, waldCorrectionAccel]
assert_statement_coupled wald_corrected_plane_identity
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, waldCorrectionAccel,
    LinearizedAreaIdentity.linEinsteinMatrix, improvedScalarStress,
    ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled improved_tensor_plane_discrepancy
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, waldCorrectionAccel,
    linEinstein, improvedScalarStress, ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled improved_tensor_plain_area_equivalence_fails_unconditional
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, waldCorrectionAccel,
    linEinstein, improvedScalarStress, ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled wald_entropy_shift_pointwise_and_equiv
  [LinearizedAreaIdentity.AdmissiblePerturbation, conformalPerturb,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea,
    LinearizedAreaIdentity.areaAccel, waldCorrection, waldCorrectionAccel,
    linEinstein, improvedScalarStress, ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled wald_entropy_shift_nonzero_witness
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel, waldCorrectionAccel,
    linEinstein, improvedScalarStress, ClassicalWaveModularEnergy.classicalWave]
assert_statement_coupled linRiemann_pureGauge_eq_zero
  [LinearizedAreaIdentity.pureGauge, linRiemann, linRicci, linScalarCurvature, linEinstein]
assert_statement_coupled pureGauge_zero_both_sides
  [LinearizedAreaIdentity.pureGauge, LinearizedAreaIdentity.AdmissiblePerturbation,
    linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel]
assert_statement_coupled pureGauge_compactSupport_nonzero_witness
  [LinearizedAreaIdentity.pureGauge, LinearizedAreaIdentity.AdmissiblePerturbation,
    linEinstein, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel]
assert_statement_coupled gravitational_wave_vacuum_zero_both_sides
  [LinearizedEinsteinExistence.localizedVacuumGW, LinearizedAreaIdentity.AdmissiblePerturbation,
    lorenzDiv, linEinstein, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    linRiemann, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel]
assert_statement_coupled ttPlaneWave_aligned_and_decay_control
  [alignedTTPlaneWave, ttPlaneWave, linEinstein,
    CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea,
    LinearizedAreaIdentity.areaAccel, linRiemann, LinearizedAreaIdentity.AdmissiblePerturbation]
assert_statement_coupled wrong_coupling_breaks_statement_one
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy, linEinstein,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, LinearizedAreaIdentity.areaAccel]
assert_statement_coupled wrong_coupling_unconditional_witness
  [LinearizedAreaIdentity.AdmissiblePerturbation,
    ClassicalWaveModularEnergy.classicalWave, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    linEinstein, CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy,
    LinearizedAreaIdentity.areaAccel]
assert_statement_coupled uncut_waves_araki_entropy_flat_ambiguity
  [massShellRestriction, LinearizedAreaIdentity.AdmissiblePerturbation,
    LinearizedAreaIdentity.areaAccel, poincareShiftedWedge, poincareOppositeWedge,
    poincareShiftedWedgeVN, wedgeWeylState, arakiRelativeEntropy,
    CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy, linEinstein,
    ClassicalWaveModularEnergy.classicalWaveStressEnergy]

end PhysProof.EntropyAreaControls
