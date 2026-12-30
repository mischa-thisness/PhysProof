import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.FreeField.PauliJordanFinitePropagation
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Entropy-Area-Einstein Controls — Controls for flat linearized free-scalar equivalence: improved-tensor failure, Wald shift, pure gauge, vacuum GW, wrong coupling, uncut ambiguity; area 1/4G assumed, not derived. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.PauliJordan
open PhysProof.BoseFockSpace
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open scoped ContDiff ComplexConjugate

namespace PhysProof.EntropyAreaControls

section SharedGeometryAndDefinitions

def stdNullVec : Fin 4 → ℝ := ![1, 1, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ := ![s, s, y 0, y 1]

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

def pullbackPerturbation (g : PoincareCover)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (sl2c_to_lorentz g.2).valᵀ *
    h (lorentzAction (sl2c_to_lorentz g.2) x + g.1) *
    (sl2c_to_lorentz g.2).val

def firstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ y : Fin 2 → ℝ,
      (pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam s y) 3 3)

def areaAccel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ y : Fin 2 → ℝ,
      deriv (deriv (fun τ : ℝ =>
        pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
          pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  smooth : Smooth Set.univ h
  symm : ∀ x, (h x)ᵀ = h x
  plane_deriv_decay : ∀ (g : PoincareCover) (s : ℝ),
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3
  ricci_null_hyperplane_integrable : ∀ (g : PoincareCover),
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
        (poincareNullDir g) (poincareNullDir g))

def flatDiv (A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => A y μ ν) x

def canonicalScalarStress (M : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => minkowskiMat) φ (fun u => M ^ 2 * u ^ 2 / 2) x

def improvementTerm (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    minkowskiMat a b * flatDalembertian (fun y => (φ y) ^ 2) x -
      pd a (pd b (fun y => (φ y) ^ 2)) x

def improvedScalarStress (M ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  canonicalScalarStress M φ x + ξ • improvementTerm φ x

def conformalPerturb (ψ : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ψ x • minkowskiMat

def pureGaugePerturb (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => pd a (fun y => ξ y b) x + pd b (fun y => ξ y a) x

def entropyAccel (M : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi *
    ∫ y : Fin 2 → ℝ,
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)

def waldCorrection (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ * ∫ y : Fin 2 → ℝ, (φ (poincareEdgeParam g s y)) ^ 2

def waldCorrectionAccel (ξ : ℝ) (φ : (Fin 4 → ℝ) → ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  2 * Real.pi * ξ *
    ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s

def compactBumpSpatial : SpatialSchwartz :=
  let b : ContDiffBump (0 : Momentum) := ⟨1, 2, by norm_num, by norm_num⟩
  b.hasCompactSupport.toSchwartzMap b.contDiff

def cutMassiveWave (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) : ℝ :=
  classicalSolution m hm compactBumpSpatial (x 0) (WithLp.toLp 2 ![x 1, x 2, x 3])

def classicalWaveFromTest (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : Fin 4 → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (2 *
    (∫ p : Momentum,
      Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) *
        Complex.I) * conj (massShellRestrictionFn m hm f p)
      ∂massShellMeasure m hm).im)

def hertzScalar (x : Fin 4 → ℝ) : ℝ :=
  (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 + 1) /
    ((x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 + 1) ^ 2 + 4 * x 0 ^ 2)

def localizedGW (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 1 ∧ b = 1 then
      2 * pd 1 (pd 2 (pd 3 hertzScalar)) x
    else if a = 2 ∧ b = 2 then
      -(2 * pd 1 (pd 2 (pd 3 hertzScalar)) x)
    else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then
      pd 2 (pd 2 (pd 3 hertzScalar)) x - pd 1 (pd 1 (pd 3 hertzScalar)) x
    else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then
      -(pd 2 (pd 1 (pd 1 hertzScalar)) x + pd 2 (pd 2 (pd 2 hertzScalar)) x)
    else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then
      pd 1 (pd 1 (pd 1 hertzScalar)) x + pd 1 (pd 2 (pd 2 hertzScalar)) x
    else
      0

def alignedPlusPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 2 ∧ j = 2 then 1 else if i = 3 ∧ j = 3 then -1 else 0

def alignedCrossPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

def alignedTTPlaneWave (fPlus fCross : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fPlus (x 0 - x 1) • alignedPlusPol + fCross (x 0 - x 1) • alignedCrossPol

def shiftedLeftRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < -(x 1 - v 1)}

def poincareShiftedWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g (shiftedRindlerWedge (s • stdNullVec))

def poincareOppositeWedge (g : PoincareCover) (s : ℝ) : Set MinkowskiSpace :=
  poincareActOnRegion g (shiftedLeftRindlerWedge (s • stdNullVec))

def poincareShiftedWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) (s : ℝ) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareShiftedWedge g s))

end SharedGeometryAndDefinitions

section PrivateInfrastructure

private theorem cont_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem norm_fin2_le_of_coords {y : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |y 0| ≤ r) (h1 : |y 1| ≤ r) : ‖y‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs] using h0
  · simpa [Real.norm_eq_abs] using h1

private theorem norm_fin2_sq_le (y : Fin 2 → ℝ) : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  have hy : ‖y‖ ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
    refine norm_fin2_le_of_coords (Real.sqrt_nonneg _) ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 1)])
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])
  calc ‖y‖ ^ 2 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y) hy 2
    _ = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)

private theorem norm_le_toLp2 {n : ℕ} (x : Fin n → ℝ) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) i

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

private theorem minkowskiMat_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [minkowskiMat, minkowskiDiag, minkowskiMetric, Matrix.diagonal]

private theorem minkowskiMat_eq_eta :
    minkowskiMat (d := 4) = eta := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [minkowskiMat, minkowskiDiag, eta, Matrix.diagonal]

private theorem lorentz_transpose_mul_minkowskiMat (Λ : RestrictedLorentzGroup) :
    Λ.valᵀ * minkowskiMat (d := 4) * Λ.val = minkowskiMat (d := 4) := by
  rw [minkowskiMat_eq_minkowskiMetric]
  exact Λ.prop.1

private theorem lorentz_mul_minkowskiMat_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMat (d := 4) * Λ.valᵀ = minkowskiMat (d := 4) := by
  have hm := lorentz_transpose_mul_minkowskiMat Λ
  have hunit : IsUnit Λ.val.det := by rw [Λ.prop.2.1]; exact isUnit_one
  have hsq : minkowskiMat (d := 4) * minkowskiMat (d := 4) = 1 := minkowskiMat_mul_self
  have h1 : Λ.valᵀ * minkowskiMat (d := 4) = minkowskiMat (d := 4) * Λ.val⁻¹ := by
    calc Λ.valᵀ * minkowskiMat (d := 4)
        = Λ.valᵀ * minkowskiMat (d := 4) * Λ.val * Λ.val⁻¹ := by
          rw [Matrix.mul_assoc (Λ.valᵀ * minkowskiMat (d := 4)),
            Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
      _ = minkowskiMat (d := 4) * Λ.val⁻¹ := by rw [hm]
  have h2 : Λ.valᵀ = minkowskiMat (d := 4) * Λ.val⁻¹ * minkowskiMat (d := 4) := by
    calc Λ.valᵀ
        = Λ.valᵀ * minkowskiMat (d := 4) * minkowskiMat (d := 4) := by
          rw [Matrix.mul_assoc, hsq, Matrix.mul_one]
      _ = minkowskiMat (d := 4) * Λ.val⁻¹ * minkowskiMat (d := 4) := by rw [h1]
  calc Λ.val * minkowskiMat (d := 4) * Λ.valᵀ
      = Λ.val * minkowskiMat (d := 4) * (minkowskiMat (d := 4) * Λ.val⁻¹ * minkowskiMat (d := 4)) := by
        rw [h2]
    _ = Λ.val * (minkowskiMat (d := 4) * minkowskiMat (d := 4)) * (Λ.val⁻¹ * minkowskiMat (d := 4)) := by
        simp only [Matrix.mul_assoc]
    _ = (Λ.val * Λ.val⁻¹) * minkowskiMat (d := 4) := by
        rw [hsq, Matrix.mul_one, Matrix.mul_assoc]
    _ = minkowskiMat (d := 4) := by
        rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

private theorem quad_minkowskiMat_stdNullVec :
    quad (minkowskiMat (d := 4)) stdNullVec stdNullVec = 0 := by
  simp [quad, stdNullVec, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem quad_minkowskiMat_poincareNullDir (g : PoincareCover) :
    quad (minkowskiMat (d := 4)) (poincareNullDir g) (poincareNullDir g) = 0 := by
  unfold poincareNullDir lorentzAction
  rw [← quad_congr, lorentz_transpose_mul_minkowskiMat, quad_minkowskiMat_stdNullVec]

private theorem quad_linEinstein_eq_linRicci_null
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x k : Fin 4 → ℝ)
    (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    quad (linEinsteinMatrix h x) k k = quad (linRicciMatrix h x) k k := by
  have hmat : linEinsteinMatrix h x =
      linRicciMatrix h x - (linScalarCurvature h x / 2) • minkowskiMat (d := 4) := by
    ext a b
    simp [linEinsteinMatrix, linRicciMatrix, linEinstein]
  rw [hmat]
  unfold quad
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change k ⬝ᵥ (linRicciMatrix h x *ᵥ k) -
      (linScalarCurvature h x / 2) * quad (minkowskiMat (d := 4)) k k = _
  rw [hk, mul_zero, sub_zero]

private theorem quad_canonicalScalarStress_null {M : ℝ} {φ : (Fin 4 → ℝ) → ℝ}
    {x k : Fin 4 → ℝ} (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    quad (canonicalScalarStress M φ x) k k = (∑ a : Fin 4, k a * pd a φ x) ^ 2 := by
  unfold canonicalScalarStress scalarStressEnergy quad
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin 4, k a * ∑ b : Fin 4, pd a φ x * pd b φ x * k b =
      (∑ a : Fin 4, k a * pd a φ x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ a : Fin 4, k a * ∑ b : Fin 4,
      minkowskiMat (d := 4) a b *
        (scalarKinetic (fun _ => minkowskiMat) φ x + M ^ 2 * φ x ^ 2 / 2) * k b =
      (scalarKinetic (fun _ => minkowskiMat) φ x + M ^ 2 * φ x ^ 2 / 2) *
        quad (minkowskiMat (d := 4)) k k := by
    unfold quad
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, hk, mul_zero, sub_zero]

private theorem pd_linear_affine {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (a x : Fin 4 → ℝ) (c : Fin 4) :
    pd c (fun y => f (M *ᵥ y + a)) x = ∑ e : Fin 4, M e c * pd e f (M *ᵥ x + a) := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := M.mulVecLin.toContinuousLinearMap
  have haff : HasFDerivAt (fun y : Fin 4 → ℝ => M *ᵥ y + a) L x :=
    L.hasFDerivAt.add_const a
  have hfd : HasFDerivAt f (fderiv ℝ f (M *ᵥ x + a)) (M *ᵥ x + a) :=
    (hf.differentiable (by simp) (M *ᵥ x + a)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => f (M *ᵥ y + a)) ((fderiv ℝ f (M *ᵥ x + a)).comp L) x :=
    hfd.comp x haff
  rw [pd, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hL : L (Pi.single c (1 : ℝ)) = ∑ e : Fin 4, M e c • (Pi.single e (1 : ℝ) : Fin 4 → ℝ) := by
    ext i
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c, Finset.sum_eq_single i]
    · simp
    · intro e _ hei; simp [Pi.single_eq_of_ne (Ne.symm hei)]
    · simp
    · intro j _ hjc; simp [Pi.single_eq_of_ne hjc]
    · simp
  rw [hL, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, pd]

private theorem pd2_linear_affine {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (a x : Fin 4 → ℝ) (c d : Fin 4) :
    pd c (pd d (fun y => f (M *ᵥ y + a))) x =
      ∑ r : Fin 4, ∑ s : Fin 4, M r c * M s d * pd r (pd s f) (M *ᵥ x + a) := by
  have h1 : pd d (fun y => f (M *ᵥ y + a)) =
      fun y => ∑ s : Fin 4, M s d * pd s f (M *ᵥ y + a) := by
    ext y; exact pd_linear_affine hf M a y d
  have haff_cd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => M *ᵥ y + a) :=
    M.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have hpdf : ∀ s : Fin 4, ContDiff ℝ ∞ (pd s f) := fun s =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn s)
  have hdiff_s : ∀ s : Fin 4, DifferentiableAt ℝ (fun y => M s d * pd s f (M *ᵥ y + a)) x :=
    fun s => (((hpdf s).comp haff_cd).differentiable (by simp) x).const_mul (M s d)
  rw [h1, pd_sum Finset.univ (fun s _ => hdiff_s s)]
  have hterm : ∀ s : Fin 4,
      pd c (fun y => M s d * pd s f (M *ᵥ y + a)) x =
        ∑ r : Fin 4, M r c * M s d * pd r (pd s f) (M *ᵥ x + a) := by
    intro s
    have hds : DifferentiableAt ℝ (fun y => pd s f (M *ᵥ y + a)) x :=
      ((hpdf s).comp haff_cd).differentiable (by simp) x
    rw [pd_const_mul _ hds, pd_linear_affine (hpdf s) M a x c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [hterm]
  exact Finset.sum_comm

private theorem pd_neg {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : Fin 4) :
    pd c (fun y => -f y) x = -pd c f x := by
  have h : (fun y => -f y) = fun y => (-1 : ℝ) * f y := funext fun y => by ring
  rw [h, pd_const_mul (-1) hf c]; ring

private theorem smooth_univ_iff {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} :
    Smooth Set.univ h ↔ ∀ a b, ContDiff ℝ ∞ (fun x => h x a b) := by
  constructor
  · intro hh a b; exact contDiffOn_univ.mp (hh a b)
  · intro hh a b; exact (hh a b).contDiffOn

private theorem pullbackPerturbation_smooth (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h) :
    Smooth Set.univ (pullbackPerturbation g h) := by
  intro a b
  have haff : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => lorentzAction (sl2c_to_lorentz g.2) x + g.1) :=
    (sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have heq : (fun x => pullbackPerturbation g h x a b) =
      fun x => ∑ p : Fin 4, ∑ q : Fin 4,
        (sl2c_to_lorentz g.2).val p a * (sl2c_to_lorentz g.2).val q b *
          h (lorentzAction (sl2c_to_lorentz g.2) x + g.1) p q := by
    ext x
    simp only [pullbackPerturbation, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [heq]
  exact (ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
    contDiff_const.mul ((contDiffOn_univ.mp (hh p q)).comp haff)).contDiffOn

private theorem pullbackPerturbation_symm (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hsymm : ∀ x, (h x)ᵀ = h x) (x : Fin 4 → ℝ) :
    (pullbackPerturbation g h x)ᵀ = pullbackPerturbation g h x := by
  unfold pullbackPerturbation
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc]

private theorem pullbackPerturbation_one (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) :
    pullbackPerturbation (0, 1) h = h := by
  ext x a b
  simp [pullbackPerturbation, lorentzAction]

private theorem pullbackPerturbation_zero (g : PoincareCover) :
    pullbackPerturbation g (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext x a b
  simp [pullbackPerturbation]

private theorem pullbackPerturbation_add (g : PoincareCover)
    (h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    pullbackPerturbation g (fun y => h₁ y + h₂ y) x =
      pullbackPerturbation g h₁ x + pullbackPerturbation g h₂ x := by
  unfold pullbackPerturbation
  simp [Matrix.mul_add, Matrix.add_mul]

private theorem pullbackPerturbation_sub (g : PoincareCover)
    (h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    pullbackPerturbation g (fun y => h₁ y - h₂ y) x =
      pullbackPerturbation g h₁ x - pullbackPerturbation g h₂ x := by
  unfold pullbackPerturbation
  simp [Matrix.mul_sub, Matrix.sub_mul]

private theorem pullbackPerturbation_smul (g : PoincareCover) (c : ℝ)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    pullbackPerturbation g (fun y => c • h y) x = c • pullbackPerturbation g h x := by
  unfold pullbackPerturbation
  simp

private theorem pullbackPerturbation_conformal (g : PoincareCover)
    (ψ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    pullbackPerturbation g (conformalPerturb ψ) x =
      conformalPerturb (fun y => ψ (lorentzAction (sl2c_to_lorentz g.2) y + g.1)) x := by
  unfold pullbackPerturbation conformalPerturb
  rw [Matrix.mul_smul, Matrix.smul_mul, lorentz_transpose_mul_minkowskiMat]

private theorem pd_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (c a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (fun y => pullbackPerturbation g h y a b) x =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        (sl2c_to_lorentz g.2).val p a * (sl2c_to_lorentz g.2).val q b *
          (sl2c_to_lorentz g.2).val r c *
            pd r (fun y => h y p q) (lorentzAction (sl2c_to_lorentz g.2) x + g.1) := by
  set Λ := (sl2c_to_lorentz g.2).val
  have haff : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Λ *ᵥ y + g.1) :=
    Λ.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have heq : (fun y => pullbackPerturbation g h y a b) =
      fun y => ∑ p : Fin 4, ∑ q : Fin 4,
        (Λ p a * Λ q b) * h (Λ *ᵥ y + g.1) p q := by
    ext y
    simp only [pullbackPerturbation, lorentzAction, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hdiff_pq : ∀ p q : Fin 4,
      DifferentiableAt ℝ (fun y => (Λ p a * Λ q b) * h (Λ *ᵥ y + g.1) p q) x := fun p q =>
    (((contDiffOn_univ.mp (hh p q)).comp haff).differentiable (by simp) x).const_mul _
  rw [heq, pd_sum Finset.univ fun p _ => DifferentiableAt.fun_sum fun q _ => hdiff_pq p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pd_sum Finset.univ fun q _ => hdiff_pq p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hdq : DifferentiableAt ℝ (fun y => h (Λ *ᵥ y + g.1) p q) x :=
    ((contDiffOn_univ.mp (hh p q)).comp haff).differentiable (by simp) x
  rw [pd_const_mul _ hdq, pd_linear_affine (contDiffOn_univ.mp (hh p q)) Λ g.1 x c, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by unfold lorentzAction; ring

private theorem pd2_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (c d a b : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d (fun y => pullbackPerturbation g h y a b)) x =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        (sl2c_to_lorentz g.2).val p a * (sl2c_to_lorentz g.2).val q b *
          (sl2c_to_lorentz g.2).val r c * (sl2c_to_lorentz g.2).val s d *
            pd r (pd s (fun y => h y p q)) (lorentzAction (sl2c_to_lorentz g.2) x + g.1) := by
  set Λ := (sl2c_to_lorentz g.2).val
  have haff : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Λ *ᵥ y + g.1) :=
    Λ.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have h1 : pd d (fun y => pullbackPerturbation g h y a b) =
      fun y => ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        (Λ p a * Λ q b * Λ s d) * pd s (fun z => h z p q) (Λ *ᵥ y + g.1) := by
    ext y
    exact pd_pullbackPerturbation g hh d a b y
  have hpdf : ∀ p q s : Fin 4, ContDiff ℝ ∞ (pd s (fun z => h z p q)) := fun p q s =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hh p q) s)
  have hdiff_pqs : ∀ p q s : Fin 4,
      DifferentiableAt ℝ (fun y => (Λ p a * Λ q b * Λ s d) * pd s (fun z => h z p q) (Λ *ᵥ y + g.1)) x :=
    fun p q s => (((hpdf p q s).comp haff).differentiable (by simp) x).const_mul _
  rw [h1, pd_sum Finset.univ fun p _ => DifferentiableAt.fun_sum fun q _ =>
    DifferentiableAt.fun_sum fun s _ => hdiff_pqs p q s]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pd_sum Finset.univ fun q _ => DifferentiableAt.fun_sum fun s _ => hdiff_pqs p q s]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pd_sum Finset.univ fun s _ => hdiff_pqs p q s]
  have hinner : ∀ s : Fin 4,
      pd c (fun y => (Λ p a * Λ q b * Λ s d) * pd s (fun z => h z p q) (Λ *ᵥ y + g.1)) x =
        ∑ r : Fin 4, Λ p a * Λ q b * Λ r c * Λ s d *
          pd r (pd s (fun z => h z p q)) (Λ *ᵥ x + g.1) := by
    intro s
    have hds : DifferentiableAt ℝ (fun y => pd s (fun z => h z p q) (Λ *ᵥ y + g.1)) x :=
      ((hpdf p q s).comp haff).differentiable (by simp) x
    rw [pd_const_mul _ hds, pd_linear_affine (hpdf p q s) Λ g.1 x c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp only [hinner]
  exact Finset.sum_comm

private theorem lorentz_eta_sum (Λ : RestrictedLorentzGroup) (r s : Fin 4) :
    ∑ α : Fin 4, minkowskiMat (d := 4) α α * Λ.val r α * Λ.val s α =
      minkowskiMat (d := 4) r s := by
  have hm := congrFun (congrFun (lorentz_mul_minkowskiMat_transpose Λ) r) s
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hm
  rw [← hm]
  have hrow : ∀ β : Fin 4,
      (∑ α : Fin 4, Λ.val r α * minkowskiMat (d := 4) α β) * Λ.val s β =
        minkowskiMat (d := 4) β β * Λ.val r β * Λ.val s β := by
    intro β
    rw [Finset.sum_eq_single β]
    · ring
    · intro α _ hαβ; rw [minkowskiMat_offdiag hαβ, mul_zero]
    · simp
  exact (Finset.sum_congr rfl fun β _ => (hrow β).symm)

private theorem sum_eta_lorentz_contract (Λ : RestrictedLorentzGroup)
    (F : Fin 4 → Fin 4 → ℝ) :
    ∑ α : Fin 4, minkowskiMat (d := 4) α α *
      (∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α * F r s) =
    ∑ a : Fin 4, minkowskiMat (d := 4) a a * F a a := by
  calc ∑ α : Fin 4, minkowskiMat (d := 4) α α *
          (∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α * F r s)
      = ∑ α : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          minkowskiMat (d := 4) α α * Λ.val r α * Λ.val s α * F r s := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ r : Fin 4, ∑ s : Fin 4,
          (∑ α : Fin 4, minkowskiMat (d := 4) α α * Λ.val r α * Λ.val s α) * F r s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ a : Fin 4, minkowskiMat (d := 4) a a * F a a := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [lorentz_eta_sum Λ r r]
        · intro s _ hsr
          rw [lorentz_eta_sum Λ r s, minkowskiMat_offdiag (Ne.symm hsr), zero_mul]
        · simp

private theorem linRicci_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (pullbackPerturbation g h) b d x =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (sl2c_to_lorentz g.2).val p b * (sl2c_to_lorentz g.2).val q d *
          linRicci h p q (lorentzAction (sl2c_to_lorentz g.2) x + g.1) := by
  set Λ := sl2c_to_lorentz g.2
  set y := lorentzAction Λ x + g.1
  have hpb := pullbackPerturbation_smooth g hh
  have hric : ∀ (H : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (hH : Smooth Set.univ H)
      (u v : Fin 4) (z : Fin 4 → ℝ),
      linRicci H u v z =
        1 / 2 * ∑ α : Fin 4, minkowskiMat (d := 4) α α *
          (pd α (pd u (fun w => H w v α)) z - pd α (pd α (fun w => H w v u)) z -
            pd v (pd u (fun w => H w α α)) z + pd v (pd α (fun w => H w α u)) z) := by
    intro H hH u v z
    unfold linRicci
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [linRiemann_formula isOpen_univ hH (mem_univ z) α u α v]
    ring
  rw [hric _ hpb b d x]
  have hT1 : ∑ α : Fin 4, minkowskiMat (d := 4) α α *
        pd α (pd b (fun w => pullbackPerturbation g h w d α)) x =
      ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d *
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (pd p (fun w => h w q a)) y := by
    have hstep : ∀ α : Fin 4, pd α (pd b (fun w => pullbackPerturbation g h w d α)) x =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
          (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd r (pd p (fun w => h w q s)) y) := by
      intro α
      rw [pd2_pullbackPerturbation g hh α b d α x]
      calc ∑ q : Fin 4, ∑ s : Fin 4, ∑ r : Fin 4, ∑ p : Fin 4,
              Λ.val q d * Λ.val s α * Λ.val r α * Λ.val p b * pd r (pd p (fun w => h w q s)) y
          = ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4, ∑ p : Fin 4,
              Λ.val r α * Λ.val s α * (Λ.val p b * Λ.val q d * pd r (pd p (fun w => h w q s)) y) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
              (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd r (pd p (fun w => h w q s)) y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [sum_eta_lorentz_contract Λ]
    calc ∑ a : Fin 4, minkowskiMat (d := 4) a a *
            ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd a (pd p (fun w => h w q a)) y
        = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            Λ.val p b * Λ.val q d * (minkowskiMat (d := 4) a a * pd a (pd p (fun w => h w q a)) y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
  have hT2 : ∑ α : Fin 4, minkowskiMat (d := 4) α α *
        pd α (pd α (fun w => pullbackPerturbation g h w d b)) x =
      ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d *
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd a (pd a (fun w => h w q p)) y := by
    have hstep : ∀ α : Fin 4, pd α (pd α (fun w => pullbackPerturbation g h w d b)) x =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
          (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd r (pd s (fun w => h w q p)) y) := by
      intro α
      rw [pd2_pullbackPerturbation g hh α α d b x]
      calc ∑ q : Fin 4, ∑ p : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
              Λ.val q d * Λ.val p b * Λ.val r α * Λ.val s α * pd r (pd s (fun w => h w q p)) y
          = ∑ q : Fin 4, ∑ r : Fin 4, ∑ p : Fin 4, ∑ s : Fin 4,
              Λ.val r α * Λ.val s α * (Λ.val p b * Λ.val q d * pd r (pd s (fun w => h w q p)) y) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
              (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd r (pd s (fun w => h w q p)) y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            trans ∑ q : Fin 4, ∑ s : Fin 4, ∑ p : Fin 4,
              Λ.val r α * Λ.val s α * (Λ.val p b * Λ.val q d * pd r (pd s (fun w => h w q p)) y)
            · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [sum_eta_lorentz_contract Λ]
    calc ∑ a : Fin 4, minkowskiMat (d := 4) a a *
            ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd a (pd a (fun w => h w q p)) y
        = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            Λ.val p b * Λ.val q d * (minkowskiMat (d := 4) a a * pd a (pd a (fun w => h w q p)) y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
  have hT3 : ∑ α : Fin 4, minkowskiMat (d := 4) α α *
        pd d (pd b (fun w => pullbackPerturbation g h w α α)) x =
      ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d *
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd q (pd p (fun w => h w a a)) y := by
    have hstep : ∀ α : Fin 4, pd d (pd b (fun w => pullbackPerturbation g h w α α)) x =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
          (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd q (pd p (fun w => h w r s)) y) := by
      intro α
      rw [pd2_pullbackPerturbation g hh d b α α x]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hstep]
    rw [sum_eta_lorentz_contract Λ]
    calc ∑ a : Fin 4, minkowskiMat (d := 4) a a *
            ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd q (pd p (fun w => h w a a)) y
        = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            Λ.val p b * Λ.val q d * (minkowskiMat (d := 4) a a * pd q (pd p (fun w => h w a a)) y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
  have hT4 : ∑ α : Fin 4, minkowskiMat (d := 4) α α *
        pd d (pd α (fun w => pullbackPerturbation g h w α b)) x =
      ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d *
        ∑ a : Fin 4, minkowskiMat (d := 4) a a * pd q (pd a (fun w => h w a p)) y := by
    have hstep : ∀ α : Fin 4, pd d (pd α (fun w => pullbackPerturbation g h w α b)) x =
        ∑ r : Fin 4, ∑ s : Fin 4, Λ.val r α * Λ.val s α *
          (∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd q (pd s (fun w => h w r p)) y) := by
      intro α
      rw [pd2_pullbackPerturbation g hh d α α b x]
      refine Finset.sum_congr rfl fun r _ => ?_
      trans ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        Λ.val r α * Λ.val p b * Λ.val q d * Λ.val s α * pd q (pd s (fun w => h w r p)) y
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hstep]
    rw [sum_eta_lorentz_contract Λ]
    calc ∑ a : Fin 4, minkowskiMat (d := 4) a a *
            ∑ p : Fin 4, ∑ q : Fin 4, Λ.val p b * Λ.val q d * pd q (pd a (fun w => h w a p)) y
        = ∑ a : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            Λ.val p b * Λ.val q d * (minkowskiMat (d := 4) a a * pd q (pd a (fun w => h w a p)) y) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hT1, hT2, hT3, hT4]
  simp only [hric h hh, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private theorem quad_linRicci_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (s : ℝ) (y : Fin 2 → ℝ) :
    quad (linRicciMatrix (pullbackPerturbation g h) (stdEdgeParam s y)) stdNullVec stdNullVec =
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) := by
  have hmat : linRicciMatrix (pullbackPerturbation g h) (stdEdgeParam s y) =
      (sl2c_to_lorentz g.2).valᵀ * linRicciMatrix h (poincareEdgeParam g s y) *
        (sl2c_to_lorentz g.2).val := by
    ext b d
    simp only [linRicciMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      linRicci_pullbackPerturbation g hh b d (stdEdgeParam s y), poincareEdgeParam,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hmat, quad_congr]
  rfl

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

private theorem linRiemann_smul {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (r : ℝ) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    linRiemann (fun y => r • h y) a b c d x = r * linRiemann h a b c d x := by
  have hsm : Smooth Set.univ (fun y => r • h y) := fun i j => contDiffOn_const.mul (hh i j)
  rw [linRiemann_formula isOpen_univ hsm (mem_univ x),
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
  simp only [linRicci, linRiemann_add hh₁ hh₂, Finset.sum_add_distrib]

private theorem linRicci_smul {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (r : ℝ) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => r • h y) b d x = r * linRicci h b d x := by
  simp only [linRicci, linRiemann_smul hh r, Finset.mul_sum]

private theorem linRicci_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (fun y => h₁ y - h₂ y) b d x = linRicci h₁ b d x - linRicci h₂ b d x := by
  have heq : (fun y => h₁ y - h₂ y) = fun y => h₁ y + (-1 : ℝ) • h₂ y := by
    ext y a b; simp [sub_eq_add_neg]
  have hneg : Smooth Set.univ (fun y => (-1 : ℝ) • h₂ y) := fun i j =>
    contDiffOn_const.mul (hh₂ i j)
  rw [heq, linRicci_add hh₁ hneg, linRicci_smul hh₂ (-1)]
  ring

private theorem linRicci_zero (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) b d x = 0 := by
  have h := linRicci_smul (h := (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ))
    (fun _ _ => contDiffOn_const) 0 b d x
  have h0 : (fun y : Fin 4 → ℝ => (0 : ℝ) • (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) y) = 0 := by
    ext y a b; simp
  rw [h0, zero_mul] at h
  exact h

private theorem linEinsteinMatrix_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (x : Fin 4 → ℝ) :
    linEinsteinMatrix (fun y => h₁ y + h₂ y) x =
      linEinsteinMatrix h₁ x + linEinsteinMatrix h₂ x := by
  ext b d
  simp only [linEinsteinMatrix, Matrix.of_apply, Matrix.add_apply, linEinstein,
    linScalarCurvature, linRicci_add hh₁ hh₂, mul_add, Finset.sum_add_distrib]
  ring

private theorem linEinsteinMatrix_smul {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (r : ℝ) (x : Fin 4 → ℝ) :
    linEinsteinMatrix (fun y => r • h y) x = r • linEinsteinMatrix h x := by
  ext b d
  simp only [linEinsteinMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, linEinstein,
    linScalarCurvature, linRicci_smul hh r]
  have hsum : ∑ a : Fin 4, ∑ e : Fin 4, minkowskiMat a e * (r * linRicci h a e x) =
      r * ∑ a : Fin 4, ∑ e : Fin 4, minkowskiMat a e * linRicci h a e x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  ring

private theorem linEinsteinMatrix_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : Smooth Set.univ h₁) (hh₂ : Smooth Set.univ h₂) (x : Fin 4 → ℝ) :
    linEinsteinMatrix (fun y => h₁ y - h₂ y) x =
      linEinsteinMatrix h₁ x - linEinsteinMatrix h₂ x := by
  have heq : (fun y => h₁ y - h₂ y) = fun y => h₁ y + (-1 : ℝ) • h₂ y := by
    ext y a b; simp [sub_eq_add_neg]
  have hneg : Smooth Set.univ (fun y => (-1 : ℝ) • h₂ y) := fun i j =>
    contDiffOn_const.mul (hh₂ i j)
  rw [heq, linEinsteinMatrix_add hh₁ hneg, linEinsteinMatrix_smul hh₂ (-1)]
  ext b d; simp [sub_eq_add_neg]

private theorem linEinsteinMatrix_zero (x : Fin 4 → ℝ) :
    linEinsteinMatrix (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) x = 0 := by
  ext b d
  simp [linEinsteinMatrix, linEinstein, linScalarCurvature, linRicci_zero]

private def nullDeriv (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pd 0 f x + pd 1 f x

private def transDiv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  nullDeriv (fun y => h y 0 i + h y 1 i) x -
    (1 / 2 : ℝ) * pd i (fun y => h y 0 0 + 2 * h y 0 1 + h y 1 1) x

private theorem hasDerivAt_stdEdge {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => f (stdEdgeParam τ y)) (nullDeriv f (stdEdgeParam s y)) s := by
  let γ : ℝ → (Fin 4 → ℝ) := fun τ => stdEdgeParam τ y
  have hγ : HasDerivAt γ stdNullVec s := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [γ, stdEdgeParam, stdNullVec] using hasDerivAt_id' s
    · simpa [γ, stdEdgeParam, stdNullVec] using hasDerivAt_id' s
    · simpa [γ, stdEdgeParam, stdNullVec] using hasDerivAt_const s (y 0)
    · simpa [γ, stdEdgeParam, stdNullVec] using hasDerivAt_const s (y 1)
  have hfd : HasFDerivAt f (fderiv ℝ f (stdEdgeParam s y)) (stdEdgeParam s y) :=
    (hf.differentiable (by simp) (stdEdgeParam s y)).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt s hγ
  refine hcomp.congr_deriv ?_
  have hvec : stdNullVec = (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [stdNullVec]
  rw [hvec, map_add, nullDeriv, pd, pd]

private theorem deriv_deriv_stdEdge {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : Fin 2 → ℝ) (s : ℝ) :
    deriv (deriv (fun τ : ℝ => f (stdEdgeParam τ y))) s =
      nullDeriv (nullDeriv f) (stdEdgeParam s y) := by
  have h1 : deriv (fun τ : ℝ => f (stdEdgeParam τ y)) =
      fun τ => nullDeriv f (stdEdgeParam τ y) :=
    funext fun τ => (hasDerivAt_stdEdge hf y τ).deriv
  have hnd : ContDiff ℝ ∞ (nullDeriv f) :=
    (contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn 0)).add
      (contDiffOn_univ.mp (smooth_pd isOpen_univ hf.contDiffOn 1))
  rw [h1]
  exact (hasDerivAt_stdEdge hnd y s).deriv

private theorem deriv_deriv_poincareEdge {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (g : PoincareCover) (y : Fin 2 → ℝ) (s : ℝ) :
    deriv (deriv (fun τ : ℝ => f (poincareEdgeParam g τ y))) s =
      ∑ a : Fin 4, ∑ b : Fin 4,
        poincareNullDir g a * poincareNullDir g b * pd a (pd b f) (poincareEdgeParam g s y) := by
  set Λ := (sl2c_to_lorentz g.2).val
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => Λ *ᵥ z + g.1) :=
    Λ.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have hcomp : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => f (Λ *ᵥ z + g.1)) := hf.comp haff
  have heq : (fun τ : ℝ => f (poincareEdgeParam g τ y)) =
      fun τ => (fun z => f (Λ *ᵥ z + g.1)) (stdEdgeParam τ y) := rfl
  rw [heq, deriv_deriv_stdEdge hcomp y s]
  have hnd : nullDeriv (nullDeriv (fun z => f (Λ *ᵥ z + g.1))) (stdEdgeParam s y) =
      pd 0 (pd 0 (fun z => f (Λ *ᵥ z + g.1))) (stdEdgeParam s y) +
      pd 0 (pd 1 (fun z => f (Λ *ᵥ z + g.1))) (stdEdgeParam s y) +
      pd 1 (pd 0 (fun z => f (Λ *ᵥ z + g.1))) (stdEdgeParam s y) +
      pd 1 (pd 1 (fun z => f (Λ *ᵥ z + g.1))) (stdEdgeParam s y) := by
    have h0 := differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hcomp.contDiffOn 0) (mem_univ (stdEdgeParam s y))
    have h1 := differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hcomp.contDiffOn 1) (mem_univ (stdEdgeParam s y))
    unfold nullDeriv
    rw [pd_add h0 h1 0, pd_add h0 h1 1]
    ring
  rw [hnd]
  simp only [pd2_linear_affine hf Λ g.1 (stdEdgeParam s y)]
  have hdir : ∀ a : Fin 4, poincareNullDir g a = Λ a 0 + Λ a 1 := by
    intro a
    simp [poincareNullDir, lorentzAction, stdNullVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Λ]
  simp only [hdir, poincareEdgeParam, lorentzAction]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem quad_linRicci_stdNull_eq_div_sub
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x) (x : Fin 4 → ℝ) :
    quad (linRicciMatrix h x) stdNullVec stdNullVec =
      pd 2 (transDiv h 2) x + pd 3 (transDiv h 3) x -
        (1 / 2 : ℝ) * nullDeriv (nullDeriv (fun y => h y 2 2 + h y 3 3)) x := by
  have hsym : ∀ y u v, h y u v = h y v u := fun y u v =>
    congrFun (congrFun (hsymm y) v) u
  have hpd_sym : ∀ u v i j, pd u (pd v (fun y => h y i j)) x =
      pd u (pd v (fun y => h y j i)) x := fun u v i j => by
    refine pd_congr isOpen_univ (fun y _ => ?_) (mem_univ x) u
    exact pd_congr isOpen_univ (fun z _ => hsym z i j) (mem_univ y) v
  have hpd_c : ∀ u v i j, pd u (pd v (fun y => h y i j)) x =
      pd v (pd u (fun y => h y i j)) x := fun u v i j =>
    pd_comm isOpen_univ (hh i j) (mem_univ x) u v
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x := fun i j =>
    hh.apply_differentiableAt isOpen_univ (mem_univ x) i j
  have hdiff_pd : ∀ c i j, DifferentiableAt ℝ (pd c (fun y => h y i j)) x := fun c i j =>
    differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh i j) c) (mem_univ x)
  have htrans : ∀ i : Fin 4, pd i (transDiv h i) x =
      pd i (pd 0 (fun y => h y 0 i)) x + pd i (pd 0 (fun y => h y 1 i)) x +
      pd i (pd 1 (fun y => h y 0 i)) x + pd i (pd 1 (fun y => h y 1 i)) x -
      (1 / 2 : ℝ) * (pd i (pd i (fun y => h y 0 0)) x +
        2 * pd i (pd i (fun y => h y 0 1)) x + pd i (pd i (fun y => h y 1 1)) x) := by
    intro i
    have hfun : transDiv h i = fun y =>
        (pd 0 (fun z => h z 0 i) y + pd 0 (fun z => h z 1 i) y +
          (pd 1 (fun z => h z 0 i) y + pd 1 (fun z => h z 1 i) y)) -
        (1 / 2 : ℝ) * (pd i (fun z => h z 0 0) y + 2 * pd i (fun z => h z 0 1) y +
          pd i (fun z => h z 1 1) y) := by
      ext y
      unfold transDiv nullDeriv
      have d0i := hh.apply_differentiableAt isOpen_univ (mem_univ y) 0 i
      have d1i := hh.apply_differentiableAt isOpen_univ (mem_univ y) 1 i
      have d00 := hh.apply_differentiableAt isOpen_univ (mem_univ y) 0 0
      have d01 := hh.apply_differentiableAt isOpen_univ (mem_univ y) 0 1
      have d11 := hh.apply_differentiableAt isOpen_univ (mem_univ y) 1 1
      rw [pd_add d0i d1i 0, pd_add d0i d1i 1,
        pd_add (d00.fun_add (d01.const_mul 2)) d11 i,
        pd_add d00 (d01.const_mul 2) i, pd_const_mul 2 d01 i]
    rw [hfun]
    have ha := ((hdiff_pd 0 0 i).fun_add (hdiff_pd 0 1 i)).fun_add
      ((hdiff_pd 1 0 i).fun_add (hdiff_pd 1 1 i))
    have hb := ((hdiff_pd i 0 0).fun_add ((hdiff_pd i 0 1).const_mul 2)).fun_add (hdiff_pd i 1 1)
    rw [pd_sub ha (hb.const_mul _),
      pd_add ((hdiff_pd 0 0 i).fun_add (hdiff_pd 0 1 i))
        ((hdiff_pd 1 0 i).fun_add (hdiff_pd 1 1 i)),
      pd_add (hdiff_pd 0 0 i) (hdiff_pd 0 1 i),
      pd_add (hdiff_pd 1 0 i) (hdiff_pd 1 1 i),
      pd_const_mul _ hb,
      pd_add ((hdiff_pd i 0 0).fun_add ((hdiff_pd i 0 1).const_mul 2)) (hdiff_pd i 1 1),
      pd_add (hdiff_pd i 0 0) ((hdiff_pd i 0 1).const_mul 2),
      pd_const_mul 2 (hdiff_pd i 0 1)]
    ring
  have hnd22 : nullDeriv (nullDeriv (fun y => h y 2 2 + h y 3 3)) x =
      pd 0 (pd 0 (fun y => h y 2 2)) x + pd 0 (pd 0 (fun y => h y 3 3)) x +
      pd 0 (pd 1 (fun y => h y 2 2)) x + pd 0 (pd 1 (fun y => h y 3 3)) x +
      pd 1 (pd 0 (fun y => h y 2 2)) x + pd 1 (pd 0 (fun y => h y 3 3)) x +
      pd 1 (pd 1 (fun y => h y 2 2)) x + pd 1 (pd 1 (fun y => h y 3 3)) x := by
    have hfun : nullDeriv (fun y => h y 2 2 + h y 3 3) = fun y =>
        (pd 0 (fun z => h z 2 2) y + pd 0 (fun z => h z 3 3) y) +
        (pd 1 (fun z => h z 2 2) y + pd 1 (fun z => h z 3 3) y) := by
      ext y
      unfold nullDeriv
      rw [pd_add (hh.apply_differentiableAt isOpen_univ (mem_univ y) 2 2)
        (hh.apply_differentiableAt isOpen_univ (mem_univ y) 3 3) 0,
        pd_add (hh.apply_differentiableAt isOpen_univ (mem_univ y) 2 2)
        (hh.apply_differentiableAt isOpen_univ (mem_univ y) 3 3) 1]
    change pd 0 (nullDeriv (fun y => h y 2 2 + h y 3 3)) x +
      pd 1 (nullDeriv (fun y => h y 2 2 + h y 3 3)) x = _
    rw [hfun]
    have ha := (hdiff_pd 0 2 2).fun_add (hdiff_pd 0 3 3)
    have hb := (hdiff_pd 1 2 2).fun_add (hdiff_pd 1 3 3)
    rw [pd_add ha hb 0, pd_add ha hb 1,
      pd_add (hdiff_pd 0 2 2) (hdiff_pd 0 3 3) 0,
      pd_add (hdiff_pd 1 2 2) (hdiff_pd 1 3 3) 0,
      pd_add (hdiff_pd 0 2 2) (hdiff_pd 0 3 3) 1,
      pd_add (hdiff_pd 1 2 2) (hdiff_pd 1 3 3) 1]
    ring
  have hlhs : quad (linRicciMatrix h x) stdNullVec stdNullVec =
      linRicci h 0 0 x + linRicci h 0 1 x + linRicci h 1 0 x + linRicci h 1 1 x := by
    simp [quad, linRicciMatrix, stdNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hlhs, htrans 2, htrans 3, hnd22]
  simp only [linRicci, linRiemann_formula isOpen_univ hh (mem_univ x),
    Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
  norm_num
  have c1 := hpd_sym 0 0 1 0
  have c2 := hpd_sym 0 1 1 0
  have c3 := hpd_sym 1 0 1 0
  have c4 := hpd_sym 1 1 1 0
  have c5 := hpd_sym 0 2 2 0
  have c6 := hpd_sym 0 2 2 1
  have c7 := hpd_sym 1 2 2 0
  have c8 := hpd_sym 1 2 2 1
  have c9 := hpd_sym 2 2 1 0
  have c10 := hpd_sym 0 3 3 0
  have c11 := hpd_sym 0 3 3 1
  have c12 := hpd_sym 1 3 3 0
  have c13 := hpd_sym 1 3 3 1
  have c14 := hpd_sym 3 3 1 0
  have k1 := hpd_c 0 1 0 0
  have k2 := hpd_c 0 1 0 1
  have k3 := hpd_c 0 1 1 1
  have k4 := hpd_c 0 1 2 2
  have k5 := hpd_c 0 1 3 3
  have k6 := hpd_c 0 2 0 2
  have k7 := hpd_c 0 2 1 2
  have k8 := hpd_c 1 2 0 2
  have k9 := hpd_c 1 2 1 2
  have k10 := hpd_c 0 3 0 3
  have k11 := hpd_c 0 3 1 3
  have k12 := hpd_c 1 3 0 3
  have k13 := hpd_c 1 3 1 3
  linarith

private theorem integrable_inv_cube_fin2 :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := (3 : ℝ)) (by
    rw [Module.finrank_pi, Fintype.card_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun y => ?_)
  have hpos : 0 < 1 + ‖y‖ := by positivity
  dsimp only
  rw [Real.rpow_neg hpos.le, ← one_div]
  norm_cast

private theorem integrable_of_bound_inv_cube {F : (Fin 2 → ℝ) → ℝ}
    (hF : Continuous F) {C : ℝ} (hbd : ∀ y : Fin 2 → ℝ, |F y| ≤ C / (1 + ‖y‖) ^ 3) :
    Integrable F := by
  have hC : 0 ≤ C := by
    have h0 := hbd 0
    simp only [norm_zero, add_zero, one_pow, div_one] at h0
    exact (abs_nonneg _).trans h0
  refine (integrable_inv_cube_fin2.const_mul C).mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  calc |F y| ≤ C / (1 + ‖y‖) ^ 3 := hbd y
    _ = C * (1 / (1 + ‖y‖) ^ 3) := by ring

private theorem integral_pd_fin2_zero_eq_zero {V : (Fin 2 → ℝ) → ℝ}
    (hV : ContDiff ℝ ∞ V) {C : ℝ}
    (hbdV : ∀ y : Fin 2 → ℝ, |V y| ≤ C / (1 + ‖y‖) ^ 2)
    (hbdD : ∀ y : Fin 2 → ℝ, |fderiv ℝ V y (Pi.single 0 1)| ≤ C / (1 + ‖y‖) ^ 3) :
    ∫ y : Fin 2 → ℝ, fderiv ℝ V y (Pi.single 0 1) = 0 := by
  have hDcont : Continuous (fun y : Fin 2 → ℝ => fderiv ℝ V y (Pi.single 0 1)) :=
    ((hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hDint : Integrable (fun y : Fin 2 → ℝ => fderiv ℝ V y (Pi.single 0 1)) :=
    integrable_of_bound_inv_cube hDcont hbdD
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hprod : Integrable (fun p : ℝ × ℝ => fderiv ℝ V ![p.1, p.2] (Pi.single 0 1))
      (volume.prod volume) := by
    have h1 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hDint
    refine h1.congr (Eventually.of_forall fun p => ?_)
    have heq : e.symm p = ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    rw [Function.comp_apply, heq]
  have hint_eq : (∫ y : Fin 2 → ℝ, fderiv ℝ V y (Pi.single 0 1)) =
      ∫ p : ℝ × ℝ, fderiv ℝ V ![p.1, p.2] (Pi.single 0 1) ∂(volume.prod volume) := by
    rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have heq : e.symm p = ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    dsimp only
    rw [heq]
  rw [hint_eq, integral_prod_symm _ hprod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hprod.prod_left_ae] with y1 hy1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => V ![u, y1])
      (fderiv ℝ V ![t, y1] (Pi.single 0 1)) t := by
    intro t
    have hγ : HasDerivAt (fun u : ℝ => (![u, y1] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_id' t
      · simpa using hasDerivAt_const t y1
    exact ((hV.differentiable (by simp) ![t, y1]).hasFDerivAt).comp_hasDerivAt t hγ
  have hlim_top : Tendsto (fun u : ℝ => V ![u, y1]) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u : ℝ => max C 0 / (1 + |u|) ^ 2) (fun u => ?_) ?_
    · rw [Real.norm_eq_abs]
      calc |V ![u, y1]| ≤ C / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 := hbdV ![u, y1]
        _ ≤ max C 0 / (1 + |u|) ^ 2 := by
            have hu : |u| ≤ ‖(![u, y1] : Fin 2 → ℝ)‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (![u, y1] : Fin 2 → ℝ) 0
            have h1 : 1 + |u| ≤ 1 + ‖(![u, y1] : Fin 2 → ℝ)‖ := by linarith
            have h2 : (1 + |u|) ^ 2 ≤ (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            calc C / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2
                ≤ max C 0 / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 :=
                  div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
              _ ≤ max C 0 / (1 + |u|) ^ 2 :=
                  div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) h2
    · have hinv : Tendsto (fun u : ℝ => (1 + |u|) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_abs_atTop_atTop))
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hinv).const_mul (max C 0)
  have hlim_bot : Tendsto (fun u : ℝ => V ![u, y1]) atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u : ℝ => max C 0 / (1 + |u|) ^ 2) (fun u => ?_) ?_
    · rw [Real.norm_eq_abs]
      calc |V ![u, y1]| ≤ C / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 := hbdV ![u, y1]
        _ ≤ max C 0 / (1 + |u|) ^ 2 := by
            have hu : |u| ≤ ‖(![u, y1] : Fin 2 → ℝ)‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (![u, y1] : Fin 2 → ℝ) 0
            have h1 : 1 + |u| ≤ 1 + ‖(![u, y1] : Fin 2 → ℝ)‖ := by linarith
            have h2 : (1 + |u|) ^ 2 ≤ (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            calc C / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2
                ≤ max C 0 / (1 + ‖(![u, y1] : Fin 2 → ℝ)‖) ^ 2 :=
                  div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
              _ ≤ max C 0 / (1 + |u|) ^ 2 :=
                  div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) h2
    · have hinv : Tendsto (fun u : ℝ => (1 + |u|) ^ 2) atBot atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left atBot 1 tendsto_abs_atBot_atTop)
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hinv).const_mul (max C 0)
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hy1 hlim_bot hlim_top

private theorem integral_pd_fin2_one_eq_zero {V : (Fin 2 → ℝ) → ℝ}
    (hV : ContDiff ℝ ∞ V) {C : ℝ}
    (hbdV : ∀ y : Fin 2 → ℝ, |V y| ≤ C / (1 + ‖y‖) ^ 2)
    (hbdD : ∀ y : Fin 2 → ℝ, |fderiv ℝ V y (Pi.single 1 1)| ≤ C / (1 + ‖y‖) ^ 3) :
    ∫ y : Fin 2 → ℝ, fderiv ℝ V y (Pi.single 1 1) = 0 := by
  let swap : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1)
  let swapCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      if i = 0 then ContinuousLinearMap.proj (1 : Fin 2) else ContinuousLinearMap.proj (0 : Fin 2)
  have hswap_eq : ∀ y : Fin 2 → ℝ, swap y = swapCLM y := fun y => by
    ext i
    fin_cases i
    · change Equiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) y 0 = y 1
      have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) y 1
      simpa using h1
    · change Equiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) y 1 = y 0
      have h0 := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) y 0
      simpa using h0
  have hswap_norm : ∀ y : Fin 2 → ℝ, ‖swap y‖ = ‖y‖ := fun y => by
    rw [hswap_eq]
    apply le_antisymm
    · refine norm_fin2_le_of_coords (norm_nonneg y) ?_ ?_
      · simpa [swapCLM, Real.norm_eq_abs] using norm_le_pi_norm y 1
      · simpa [swapCLM, Real.norm_eq_abs] using norm_le_pi_norm y 0
    · refine norm_fin2_le_of_coords (norm_nonneg (swapCLM y)) ?_ ?_
      · simpa [swapCLM, Real.norm_eq_abs] using norm_le_pi_norm (swapCLM y) 1
      · simpa [swapCLM, Real.norm_eq_abs] using norm_le_pi_norm (swapCLM y) 0
  let W : (Fin 2 → ℝ) → ℝ := fun y => V (swapCLM y)
  have hW : ContDiff ℝ ∞ W := hV.comp swapCLM.contDiff
  have hW_deriv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ W y (Pi.single 0 1) = fderiv ℝ V (swapCLM y) (Pi.single 1 1) := by
    intro y
    have hfd : HasFDerivAt W ((fderiv ℝ V (swapCLM y)).comp swapCLM) y :=
      ((hV.differentiable (by simp) (swapCLM y)).hasFDerivAt).comp y swapCLM.hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    have hs : swapCLM (Pi.single 0 (1 : ℝ)) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [swapCLM]
    rw [hs]
  have hW0 : ∫ y : Fin 2 → ℝ, fderiv ℝ W y (Pi.single 0 1) = 0 := by
    refine integral_pd_fin2_zero_eq_zero hW (C := C) (fun y => ?_) (fun y => ?_)
    · simpa only [W, ← hswap_eq, hswap_norm] using hbdV (swap y)
    · rw [hW_deriv]
      simpa only [← hswap_eq, hswap_norm] using hbdD (swap y)
  have hmp : MeasurePreserving swap volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1)
  rw [← hmp.integral_comp swap.measurableEmbedding]
  simpa only [hswap_eq, ← hW_deriv] using hW0

private theorem pullbackPerturbation_plane_deriv_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    (g : PoincareCover) (s : ℝ) :
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => pullbackPerturbation g h z a b) (stdEdgeParam s y)| ≤
        C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => pullbackPerturbation g h z a b)) (stdEdgeParam s y)| ≤
        C / (1 + ‖y‖) ^ 3 := by
  obtain ⟨C₀, hC₀⟩ := hh.plane_deriv_decay g s
  have hC₀_nn : 0 ≤ C₀ := by
    have h0 := (hC₀ 0 0 0 0 0).1
    simp only [norm_zero, add_zero, one_pow, div_one] at h0
    exact (abs_nonneg _).trans h0
  set Λ := (sl2c_to_lorentz g.2).val
  let M : ℝ := 1 + ∑ i : Fin 4, ∑ j : Fin 4, |Λ i j|
  have hM_ge : ∀ i j : Fin 4, |Λ i j| ≤ M := fun i j => by
    have hle1 : |Λ i j| ≤ ∑ k : Fin 4, |Λ i k| :=
      Finset.single_le_sum (f := fun k : Fin 4 => |Λ i k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ k : Fin 4, |Λ i k| ≤ ∑ r : Fin 4, ∑ k : Fin 4, |Λ r k| :=
      Finset.single_le_sum (f := fun r : Fin 4 => ∑ k : Fin 4, |Λ r k|)
        (fun r _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |Λ i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  refine ⟨256 * M ^ 4 * C₀, fun y a b c d => ⟨?_, ?_⟩⟩
  · rw [pd_pullbackPerturbation g hh.smooth c a b (stdEdgeParam s y)]
    calc |∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
            Λ p a * Λ q b * Λ r c * pd r (fun z => h z p q) (poincareEdgeParam g s y)|
        ≤ ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
            |Λ p a * Λ q b * Λ r c * pd r (fun z => h z p q) (poincareEdgeParam g s y)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _p : Fin 4, ∑ _q : Fin 4, ∑ _r : Fin 4, (M ^ 3 * (C₀ / (1 + ‖y‖) ^ 2)) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => ?_
          simp only [abs_mul]
          have h1 : |Λ p a| * |Λ q b| * |Λ r c| ≤ M ^ 3 := by
            have ha := hM_ge p a; have hb := hM_ge q b; have hc := hM_ge r c
            have h12 : |Λ p a| * |Λ q b| ≤ M * M :=
              mul_le_mul ha hb (abs_nonneg _) hM_pos.le
            have h123 : |Λ p a| * |Λ q b| * |Λ r c| ≤ M * M * M :=
              mul_le_mul h12 hc (abs_nonneg _) (by positivity)
            linarith [show M * M * M = M ^ 3 by ring]
          exact mul_le_mul h1 (hC₀ y p q r 0).1 (abs_nonneg _) (by positivity)
      _ = 64 * M ^ 3 * (C₀ / (1 + ‖y‖) ^ 2) := by
          simp [Finset.sum_const]; ring
      _ ≤ 256 * M ^ 4 * C₀ / (1 + ‖y‖) ^ 2 := by
          have hM1 : 1 ≤ M := by
            dsimp only [M]
            have : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |Λ i j| :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
            linarith
          have h64 : 64 * M ^ 3 ≤ 256 * M ^ 4 := by
            have : M ^ 3 ≤ M ^ 4 := by nlinarith [pow_nonneg hM_pos.le 3]
            linarith [pow_nonneg hM_pos.le 3]
          have : 64 * M ^ 3 * C₀ ≤ 256 * M ^ 4 * C₀ :=
            mul_le_mul_of_nonneg_right h64 hC₀_nn
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right this (by positivity)
  · rw [pd2_pullbackPerturbation g hh.smooth c d a b (stdEdgeParam s y)]
    calc |∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            Λ p a * Λ q b * Λ r c * Λ t d *
              pd r (pd t (fun z => h z p q)) (poincareEdgeParam g s y)|
        ≤ ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ t : Fin 4,
            |Λ p a * Λ q b * Λ r c * Λ t d *
              pd r (pd t (fun z => h z p q)) (poincareEdgeParam g s y)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun q _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ _p : Fin 4, ∑ _q : Fin 4, ∑ _r : Fin 4, ∑ _t : Fin 4,
            (M ^ 4 * (C₀ / (1 + ‖y‖) ^ 3)) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => ?_
          simp only [abs_mul]
          have h1 : |Λ p a| * |Λ q b| * |Λ r c| * |Λ t d| ≤ M ^ 4 := by
            have ha := hM_ge p a; have hb := hM_ge q b; have hc := hM_ge r c; have hd := hM_ge t d
            have h12 := mul_le_mul ha hb (abs_nonneg _) hM_pos.le
            have h123 := mul_le_mul h12 hc (abs_nonneg _) (by positivity)
            have h1234 := mul_le_mul h123 hd (abs_nonneg _) (by positivity)
            linarith [show M * M * M * M = M ^ 4 by ring]
          exact mul_le_mul h1 (hC₀ y p q r t).2 (abs_nonneg _) (by positivity)
      _ = 256 * M ^ 4 * C₀ / (1 + ‖y‖) ^ 3 := by
          simp [Finset.sum_const]; ring

private theorem integral_linRicci_poincare_eq_neg_areaAccel
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    (g : PoincareCover) (s : ℝ) :
    ∫ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g) =
      -areaAccel h g s := by
  set h' := pullbackPerturbation g h
  have hh' : Smooth Set.univ h' := pullbackPerturbation_smooth g hh.smooth
  have hsym' : ∀ x, (h' x)ᵀ = h' x := pullbackPerturbation_symm g hh.symm
  obtain ⟨C, hC⟩ := pullbackPerturbation_plane_deriv_decay hh g s
  have hC_nn : 0 ≤ C := by
    have h0 := (hC 0 0 0 0 0).1
    simp only [norm_zero, add_zero, one_pow, div_one] at h0
    exact (abs_nonneg _).trans h0
  have hsub : ∀ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
      (pd 2 (transDiv h' 2) (stdEdgeParam s y) + pd 3 (transDiv h' 3) (stdEdgeParam s y)) -
        (1 / 2 : ℝ) * deriv (deriv (fun τ : ℝ =>
          h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s := by
    intro y
    rw [← quad_linRicci_pullbackPerturbation g hh.smooth s y,
      quad_linRicci_stdNull_eq_div_sub hh' hsym' (stdEdgeParam s y)]
    have h2233 : ContDiff ℝ ∞ (fun z => h' z 2 2 + h' z 3 3) :=
      (contDiffOn_univ.mp (hh' 2 2)).add (contDiffOn_univ.mp (hh' 3 3))
    rw [deriv_deriv_stdEdge h2233 y s]
  let V2 : (Fin 2 → ℝ) → ℝ := fun y => transDiv h' 2 (stdEdgeParam s y)
  let V3 : (Fin 2 → ℝ) → ℝ := fun y => transDiv h' 3 (stdEdgeParam s y)
  have hstd_cd : ContDiff ℝ ∞ (stdEdgeParam s) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
  have htd_cd : ∀ i : Fin 4, ContDiff ℝ ∞ (transDiv h' i) := fun i => by
    unfold transDiv nullDeriv
    have h1 : ContDiffOn ℝ ∞ (fun z => h' z 0 i + h' z 1 i) Set.univ := (hh' 0 i).add (hh' 1 i)
    have h2 : ContDiffOn ℝ ∞ (fun z => h' z 0 0 + 2 * h' z 0 1 + h' z 1 1) Set.univ :=
      ((hh' 0 0).add (contDiffOn_const.mul (hh' 0 1))).add (hh' 1 1)
    exact ((contDiffOn_univ.mp (smooth_pd isOpen_univ h1 0)).add
      (contDiffOn_univ.mp (smooth_pd isOpen_univ h1 1))).sub
      (contDiff_const.mul (contDiffOn_univ.mp (smooth_pd isOpen_univ h2 i)))
  have hV2_deriv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ V2 y (Pi.single 0 1) = pd 2 (transDiv h' 2) (stdEdgeParam s y) := by
    intro y
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun i => match i with
        | 0 => 0
        | 1 => 0
        | 2 => ContinuousLinearMap.proj 0
        | 3 => ContinuousLinearMap.proj 1
    have hγ : HasFDerivAt (stdEdgeParam s) L y := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hasFDerivAt_const s y
      · exact hasFDerivAt_const s y
      · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt V2 ((fderiv ℝ (transDiv h' 2) (stdEdgeParam s y)).comp L) y :=
      (((htd_cd 2).differentiable (by simp) (stdEdgeParam s y)).hasFDerivAt).comp y hγ
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, pd]
    congr 1
    ext i; fin_cases i <;> simp [L]
  have hV3_deriv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ V3 y (Pi.single 1 1) = pd 3 (transDiv h' 3) (stdEdgeParam s y) := by
    intro y
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun i => match i with
        | 0 => 0
        | 1 => 0
        | 2 => ContinuousLinearMap.proj 0
        | 3 => ContinuousLinearMap.proj 1
    have hγ : HasFDerivAt (stdEdgeParam s) L y := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact hasFDerivAt_const s y
      · exact hasFDerivAt_const s y
      · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt V3 ((fderiv ℝ (transDiv h' 3) (stdEdgeParam s y)).comp L) y :=
      (((htd_cd 3).differentiable (by simp) (stdEdgeParam s y)).hasFDerivAt).comp y hγ
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, pd]
    congr 1
    ext i; fin_cases i <;> simp [L]
  have htrans_bd : ∀ (i : Fin 4) (y : Fin 2 → ℝ),
      |transDiv h' i (stdEdgeParam s y)| ≤ (6 * C) / (1 + ‖y‖) ^ 2 ∧
      |pd i (transDiv h' i) (stdEdgeParam s y)| ≤ (6 * C) / (1 + ‖y‖) ^ 3 := by
    intro i y
    have htd_eq : ∀ z : Fin 4 → ℝ, transDiv h' i z =
        pd 0 (fun w => h' w 0 i) z + pd 0 (fun w => h' w 1 i) z +
        pd 1 (fun w => h' w 0 i) z + pd 1 (fun w => h' w 1 i) z -
        (1 / 2 : ℝ) * (pd i (fun w => h' w 0 0) z + 2 * pd i (fun w => h' w 0 1) z +
          pd i (fun w => h' w 1 1) z) := by
      intro z
      unfold transDiv nullDeriv
      have d0i := hh'.apply_differentiableAt isOpen_univ (mem_univ z) 0 i
      have d1i := hh'.apply_differentiableAt isOpen_univ (mem_univ z) 1 i
      have d00 := hh'.apply_differentiableAt isOpen_univ (mem_univ z) 0 0
      have d01 := hh'.apply_differentiableAt isOpen_univ (mem_univ z) 0 1
      have d11 := hh'.apply_differentiableAt isOpen_univ (mem_univ z) 1 1
      rw [pd_add d0i d1i 0, pd_add d0i d1i 1,
        pd_add (d00.fun_add (d01.const_mul 2)) d11 i,
        pd_add d00 (d01.const_mul 2) i, pd_const_mul 2 d01 i]
      ring
    have hdiff_pd : ∀ c u v, DifferentiableAt ℝ (pd c (fun w => h' w u v)) (stdEdgeParam s y) :=
      fun c u v =>
        differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh' u v) c) (mem_univ _)
    have hpd_eq : pd i (transDiv h' i) (stdEdgeParam s y) =
        pd i (pd 0 (fun w => h' w 0 i)) (stdEdgeParam s y) +
        pd i (pd 0 (fun w => h' w 1 i)) (stdEdgeParam s y) +
        pd i (pd 1 (fun w => h' w 0 i)) (stdEdgeParam s y) +
        pd i (pd 1 (fun w => h' w 1 i)) (stdEdgeParam s y) -
        (1 / 2 : ℝ) * (pd i (pd i (fun w => h' w 0 0)) (stdEdgeParam s y) +
          2 * pd i (pd i (fun w => h' w 0 1)) (stdEdgeParam s y) +
          pd i (pd i (fun w => h' w 1 1)) (stdEdgeParam s y)) := by
      have hfun : transDiv h' i = fun z =>
          (((pd 0 (fun w => h' w 0 i) z + pd 0 (fun w => h' w 1 i) z) +
            pd 1 (fun w => h' w 0 i) z) + pd 1 (fun w => h' w 1 i) z) -
          (1 / 2 : ℝ) * ((pd i (fun w => h' w 0 0) z + 2 * pd i (fun w => h' w 0 1) z) +
            pd i (fun w => h' w 1 1) z) := funext htd_eq
      rw [hfun]
      have ha := (((hdiff_pd 0 0 i).fun_add (hdiff_pd 0 1 i)).fun_add (hdiff_pd 1 0 i)).fun_add
        (hdiff_pd 1 1 i)
      have hb := ((hdiff_pd i 0 0).fun_add ((hdiff_pd i 0 1).const_mul 2)).fun_add (hdiff_pd i 1 1)
      rw [pd_sub ha (hb.const_mul _),
        pd_add (((hdiff_pd 0 0 i).fun_add (hdiff_pd 0 1 i)).fun_add (hdiff_pd 1 0 i))
          (hdiff_pd 1 1 i),
        pd_add ((hdiff_pd 0 0 i).fun_add (hdiff_pd 0 1 i)) (hdiff_pd 1 0 i),
        pd_add (hdiff_pd 0 0 i) (hdiff_pd 0 1 i),
        pd_const_mul _ hb,
        pd_add ((hdiff_pd i 0 0).fun_add ((hdiff_pd i 0 1).const_mul 2)) (hdiff_pd i 1 1),
        pd_add (hdiff_pd i 0 0) ((hdiff_pd i 0 1).const_mul 2),
        pd_const_mul 2 (hdiff_pd i 0 1)]
    constructor
    · rw [htd_eq]
      have b1 := (hC y 0 i 0 0).1; have b2 := (hC y 1 i 0 0).1
      have b3 := (hC y 0 i 1 0).1; have b4 := (hC y 1 i 1 0).1
      have b5 := (hC y 0 0 i 0).1; have b6 := (hC y 0 1 i 0).1; have b7 := (hC y 1 1 i 0).1
      have h6 : 6 * C / (1 + ‖y‖) ^ 2 = 6 * (C / (1 + ‖y‖) ^ 2) := by ring
      rw [h6, abs_le]
      rw [abs_le] at b1 b2 b3 b4 b5 b6 b7
      constructor <;> linarith
    · rw [hpd_eq]
      have b1 := (hC y 0 i i 0).2; have b2 := (hC y 1 i i 0).2
      have b3 := (hC y 0 i i 1).2; have b4 := (hC y 1 i i 1).2
      have b5 := (hC y 0 0 i i).2; have b6 := (hC y 0 1 i i).2; have b7 := (hC y 1 1 i i).2
      have h6 : 6 * C / (1 + ‖y‖) ^ 3 = 6 * (C / (1 + ‖y‖) ^ 3) := by ring
      rw [h6, abs_le]
      rw [abs_le] at b1 b2 b3 b4 b5 b6 b7
      constructor <;> linarith
  have hD2_int : Integrable (fun y : Fin 2 → ℝ => pd 2 (transDiv h' 2) (stdEdgeParam s y)) :=
    integrable_of_bound_inv_cube
      ((contDiffOn_univ.mp (smooth_pd isOpen_univ (htd_cd 2).contDiffOn 2)).continuous.comp
        hstd_cd.continuous)
      fun y => (htrans_bd 2 y).2
  have hD3_int : Integrable (fun y : Fin 2 → ℝ => pd 3 (transDiv h' 3) (stdEdgeParam s y)) :=
    integrable_of_bound_inv_cube
      ((contDiffOn_univ.mp (smooth_pd isOpen_univ (htd_cd 3).contDiffOn 3)).continuous.comp
        hstd_cd.continuous)
      fun y => (htrans_bd 3 y).2
  have hV2_zero : ∫ y : Fin 2 → ℝ, pd 2 (transDiv h' 2) (stdEdgeParam s y) = 0 := by
    have hV2_cd : ContDiff ℝ ∞ V2 := (htd_cd 2).comp hstd_cd
    simpa only [hV2_deriv] using integral_pd_fin2_zero_eq_zero hV2_cd
      (C := 6 * C) (fun y => (htrans_bd 2 y).1)
      (fun y => by rw [hV2_deriv]; exact (htrans_bd 2 y).2)
  have hV3_zero : ∫ y : Fin 2 → ℝ, pd 3 (transDiv h' 3) (stdEdgeParam s y) = 0 := by
    have hV3_cd : ContDiff ℝ ∞ V3 := (htd_cd 3).comp hstd_cd
    simpa only [hV3_deriv] using integral_pd_fin2_one_eq_zero hV3_cd
      (C := 6 * C) (fun y => (htrans_bd 3 y).1)
      (fun y => by rw [hV3_deriv]; exact (htrans_bd 3 y).2)
  have hA_int : Integrable (fun y : Fin 2 → ℝ =>
      (1 / 2 : ℝ) * deriv (deriv (fun τ : ℝ =>
        h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s) := by
    have h2233 : ContDiff ℝ ∞ (fun z => h' z 2 2 + h' z 3 3) :=
      (contDiffOn_univ.mp (hh' 2 2)).add (contDiffOn_univ.mp (hh' 3 3))
    have heq : (fun y : Fin 2 → ℝ =>
        (1 / 2 : ℝ) * deriv (deriv (fun τ : ℝ =>
          h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s) =
        fun y => (1 / 2 : ℝ) * nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3))
          (stdEdgeParam s y) := funext fun y => by rw [deriv_deriv_stdEdge h2233 y s]
    rw [heq]
    have hnd_cd : ContDiff ℝ ∞ (nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3))) := by
      have h1 : ContDiff ℝ ∞ (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) :=
        (contDiffOn_univ.mp (smooth_pd isOpen_univ h2233.contDiffOn 0)).add
          (contDiffOn_univ.mp (smooth_pd isOpen_univ h2233.contDiffOn 1))
      exact (contDiffOn_univ.mp (smooth_pd isOpen_univ h1.contDiffOn 0)).add
        (contDiffOn_univ.mp (smooth_pd isOpen_univ h1.contDiffOn 1))
    refine integrable_of_bound_inv_cube
      (continuous_const.mul (hnd_cd.continuous.comp hstd_cd.continuous)) (C := 4 * C) fun y => ?_
    have hexp : nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) =
        pd 0 (pd 0 (fun z => h' z 2 2)) (stdEdgeParam s y) +
        pd 0 (pd 0 (fun z => h' z 3 3)) (stdEdgeParam s y) +
        pd 0 (pd 1 (fun z => h' z 2 2)) (stdEdgeParam s y) +
        pd 0 (pd 1 (fun z => h' z 3 3)) (stdEdgeParam s y) +
        pd 1 (pd 0 (fun z => h' z 2 2)) (stdEdgeParam s y) +
        pd 1 (pd 0 (fun z => h' z 3 3)) (stdEdgeParam s y) +
        pd 1 (pd 1 (fun z => h' z 2 2)) (stdEdgeParam s y) +
        pd 1 (pd 1 (fun z => h' z 3 3)) (stdEdgeParam s y) := by
      have hfun : nullDeriv (fun z => h' z 2 2 + h' z 3 3) = fun z =>
          (pd 0 (fun w => h' w 2 2) z + pd 0 (fun w => h' w 3 3) z) +
          (pd 1 (fun w => h' w 2 2) z + pd 1 (fun w => h' w 3 3) z) := by
        ext z
        unfold nullDeriv
        rw [pd_add (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 2 2)
          (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 3 3) 0,
          pd_add (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 2 2)
          (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 3 3) 1]
      have hdp : ∀ c i, DifferentiableAt ℝ (pd c (fun w => h' w i i)) (stdEdgeParam s y) :=
        fun c i =>
          differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh' i i) c) (mem_univ _)
      change pd 0 (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) +
        pd 1 (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) = _
      rw [hfun,
        pd_add ((hdp 0 2).fun_add (hdp 0 3)) ((hdp 1 2).fun_add (hdp 1 3)) 0,
        pd_add ((hdp 0 2).fun_add (hdp 0 3)) ((hdp 1 2).fun_add (hdp 1 3)) 1,
        pd_add (hdp 0 2) (hdp 0 3) 0, pd_add (hdp 1 2) (hdp 1 3) 0,
        pd_add (hdp 0 2) (hdp 0 3) 1, pd_add (hdp 1 2) (hdp 1 3) 1]
      ring
    rw [hexp]
    have b1 := (hC y 2 2 0 0).2; have b2 := (hC y 3 3 0 0).2
    have b3 := (hC y 2 2 0 1).2; have b4 := (hC y 3 3 0 1).2
    have b5 := (hC y 2 2 1 0).2; have b6 := (hC y 3 3 1 0).2
    have b7 := (hC y 2 2 1 1).2; have b8 := (hC y 3 3 1 1).2
    have h4 : 4 * C / (1 + ‖y‖) ^ 3 = 4 * (C / (1 + ‖y‖) ^ 3) := by ring
    rw [h4, abs_le]
    rw [abs_le] at b1 b2 b3 b4 b5 b6 b7 b8
    constructor <;> linarith
  have hDsum_int : Integrable (fun y : Fin 2 → ℝ =>
      pd 2 (transDiv h' 2) (stdEdgeParam s y) + pd 3 (transDiv h' 3) (stdEdgeParam s y)) :=
    hD2_int.add hD3_int
  simp_rw [hsub]
  rw [integral_sub hDsum_int hA_int, integral_add hD2_int hD3_int,
    hV2_zero, hV3_zero, add_zero, zero_sub, integral_const_mul]
  rfl

private theorem admissible_zero :
    AdmissiblePerturbation (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) where
  smooth := fun _ _ => contDiffOn_const
  symm := fun _ => Matrix.transpose_zero
  plane_deriv_decay := fun g s => ⟨0, fun y a b c d => by
    have hz : (fun z : Fin 4 → ℝ => (0 : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) z a b) =
        fun _ => 0 := rfl
    have h1 : pd c (fun _ : Fin 4 → ℝ => (0 : ℝ)) (poincareEdgeParam g s y) = 0 := pd_const 0 c
    have h2 : pd c (pd d (fun _ : Fin 4 → ℝ => (0 : ℝ))) (poincareEdgeParam g s y) = 0 := by
      have : pd d (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 d
      rw [this, pd_const]
    rw [hz, h1, h2]
    simp⟩
  ricci_null_hyperplane_integrable := fun g => by
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix 0 (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
      funext z
      have h0 : linRicciMatrix 0 (poincareEdgeParam g z.1 z.2) = 0 := by
        ext a b; exact linRicci_zero a b _
      simp [h0, quad]
    rw [heq]
    exact integrable_zero _ _ _

private theorem admissible_add {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : AdmissiblePerturbation h₁) (hh₂ : AdmissiblePerturbation h₂) :
    AdmissiblePerturbation (fun x => h₁ x + h₂ x) where
  smooth := hh₁.smooth.add hh₂.smooth
  symm := fun x => by simp [Matrix.transpose_add, hh₁.symm x, hh₂.symm x]
  plane_deriv_decay := fun g s => by
    obtain ⟨C₁, hC₁⟩ := hh₁.plane_deriv_decay g s
    obtain ⟨C₂, hC₂⟩ := hh₂.plane_deriv_decay g s
    refine ⟨C₁ + C₂, fun y a b c d => ⟨?_, ?_⟩⟩
    · change |pd c (fun z => h₁ z a b + h₂ z a b) (poincareEdgeParam g s y)| ≤ _
      rw [pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b)
        (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b)]
      calc |pd c (fun z => h₁ z a b) (poincareEdgeParam g s y) +
              pd c (fun z => h₂ z a b) (poincareEdgeParam g s y)|
          ≤ |pd c (fun z => h₁ z a b) (poincareEdgeParam g s y)| +
              |pd c (fun z => h₂ z a b) (poincareEdgeParam g s y)| := abs_add_le _ _
        _ ≤ C₁ / (1 + ‖y‖) ^ 2 + C₂ / (1 + ‖y‖) ^ 2 :=
            add_le_add (hC₁ y a b c d).1 (hC₂ y a b c d).1
        _ = (C₁ + C₂) / (1 + ‖y‖) ^ 2 := by ring
    · change |pd c (pd d (fun z => h₁ z a b + h₂ z a b)) (poincareEdgeParam g s y)| ≤ _
      have h1 : pd d (fun z => h₁ z a b + h₂ z a b) =
          fun z => pd d (fun w => h₁ w a b) z + pd d (fun w => h₂ w a b) z :=
        funext fun z => pd_add (hh₁.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b)
          (hh₂.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_add
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₁.smooth a b) d)
          (mem_univ _))
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh₂.smooth a b) d)
          (mem_univ _))]
      calc |pd c (pd d (fun z => h₁ z a b)) (poincareEdgeParam g s y) +
              pd c (pd d (fun z => h₂ z a b)) (poincareEdgeParam g s y)|
          ≤ |pd c (pd d (fun z => h₁ z a b)) (poincareEdgeParam g s y)| +
              |pd c (pd d (fun z => h₂ z a b)) (poincareEdgeParam g s y)| := abs_add_le _ _
        _ ≤ C₁ / (1 + ‖y‖) ^ 3 + C₂ / (1 + ‖y‖) ^ 3 :=
            add_le_add (hC₁ y a b c d).2 (hC₂ y a b c d).2
        _ = (C₁ + C₂) / (1 + ‖y‖) ^ 3 := by ring
  ricci_null_hyperplane_integrable := fun g => by
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix (fun x => h₁ x + h₂ x) (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) =
        fun z => quad (linRicciMatrix h₁ (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g) +
          quad (linRicciMatrix h₂ (poincareEdgeParam g z.1 z.2))
            (poincareNullDir g) (poincareNullDir g) := by
      funext z
      have hmat : linRicciMatrix (fun x => h₁ x + h₂ x) (poincareEdgeParam g z.1 z.2) =
          linRicciMatrix h₁ (poincareEdgeParam g z.1 z.2) +
            linRicciMatrix h₂ (poincareEdgeParam g z.1 z.2) := by
        ext a b; exact linRicci_add hh₁.smooth hh₂.smooth a b _
      rw [hmat]
      simp [quad, Matrix.add_mulVec, dotProduct_add]
    rw [heq]
    exact (hh₁.ricci_null_hyperplane_integrable g).add (hh₂.ricci_null_hyperplane_integrable g)

private theorem admissible_smul (r : ℝ) {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) :
    AdmissiblePerturbation (fun x => r • h x) where
  smooth := fun a b => contDiffOn_const.mul (hh.smooth a b)
  symm := fun x => by simp [Matrix.transpose_smul, hh.symm x]
  plane_deriv_decay := fun g s => by
    obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    refine ⟨|r| * C, fun y a b c d => ⟨?_, ?_⟩⟩
    · change |pd c (fun z => r * h z a b) (poincareEdgeParam g s y)| ≤ _
      rw [pd_const_mul r (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ _) a b), abs_mul]
      calc |r| * |pd c (fun z => h z a b) (poincareEdgeParam g s y)|
          ≤ |r| * (C / (1 + ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left (hC y a b c d).1 (abs_nonneg _)
        _ = |r| * C / (1 + ‖y‖) ^ 2 := by ring
    · have h1 : pd d (fun z => (r • h z) a b) = fun z => r * pd d (fun w => h w a b) z :=
        funext fun z => pd_const_mul r
          (hh.smooth.apply_differentiableAt isOpen_univ (mem_univ z) a b) d
      rw [h1, pd_const_mul r
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh.smooth a b) d)
          (mem_univ _)), abs_mul]
      calc |r| * |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)|
          ≤ |r| * (C / (1 + ‖y‖) ^ 3) := mul_le_mul_of_nonneg_left (hC y a b c d).2 (abs_nonneg _)
        _ = |r| * C / (1 + ‖y‖) ^ 3 := by ring
  ricci_null_hyperplane_integrable := fun g => by
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix (fun x => r • h x) (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) =
        fun z => r * quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g) := by
      funext z
      have hmat : linRicciMatrix (fun x => r • h x) (poincareEdgeParam g z.1 z.2) =
          r • linRicciMatrix h (poincareEdgeParam g z.1 z.2) := by
        ext a b; exact linRicci_smul hh.smooth r a b _
      rw [hmat]
      simp [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact (hh.ricci_null_hyperplane_integrable g).const_mul r

private theorem admissible_sub {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : AdmissiblePerturbation h₁) (hh₂ : AdmissiblePerturbation h₂) :
    AdmissiblePerturbation (fun x => h₁ x - h₂ x) := by
  have heq : (fun x => h₁ x - h₂ x) = fun x => h₁ x + (-1 : ℝ) • h₂ x := by
    ext x a b; simp [sub_eq_add_neg]
  rw [heq]
  exact admissible_add hh₁ (admissible_smul (-1) hh₂)

private theorem poincareEdgeParam_spacelike_lower_bound (g : PoincareCover) (s : ℝ) :
    ∃ (c B : ℝ), 0 < c ∧ ∀ y : Fin 2 → ℝ,
      c * ‖y‖ - B ≤
        ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
          poincareEdgeParam g s y 3] : Momentum)‖ - |poincareEdgeParam g s y 0| := by
  set Λ := sl2c_to_lorentz g.2
  set w : Fin 4 → ℝ := lorentzAction Λ ![s, s, 0, 0] + g.1
  let e2 : Fin 4 → ℝ := lorentzAction Λ ![0, 0, 1, 0]
  let e3 : Fin 4 → ℝ := lorentzAction Λ ![0, 0, 0, 1]
  have hlin : ∀ y : Fin 2 → ℝ,
      poincareEdgeParam g s y = w + (y 0 • e2 + y 1 • e3) := by
    intro y
    unfold poincareEdgeParam lorentzAction
    have hsplit : stdEdgeParam s y = ![s, s, 0, 0] + (y 0 • ![0, 0, 1, 0] + y 1 • ![0, 0, 0, 1]) := by
      ext i; fin_cases i <;> simp [stdEdgeParam]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [w, e2, e3, lorentzAction]
    abel
  let M : ℝ := 1 + ∑ i : Fin 4, (|e2 i| + |e3 i|)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ ∑ i : Fin 4, (|e2 i| + |e3 i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  let sp : (Fin 4 → ℝ) → Momentum := fun v => WithLp.toLp 2 ![v 1, v 2, v 3]
  have hsp_add : ∀ u v : Fin 4 → ℝ, sp (u + v) = sp u + sp v := fun u v => by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  refine ⟨1 / (2 * (4 * M)), ‖sp w‖ + |w 0|, by positivity, fun y => ?_⟩
  set v : Fin 4 → ℝ := y 0 • e2 + y 1 • e3
  have hv_sq : ‖sp v‖ ^ 2 - (v 0) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    have hq : quad (minkowskiMat (d := 4)) v v = y 0 ^ 2 + y 1 ^ 2 := by
      have hv_eq : v = lorentzAction Λ ![0, 0, y 0, y 1] := by
        have : (![0, 0, y 0, y 1] : Fin 4 → ℝ) = y 0 • ![0, 0, 1, 0] + y 1 • ![0, 0, 0, 1] := by
          ext i; fin_cases i <;> simp
        rw [this]; unfold lorentzAction
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        rfl
      rw [hv_eq]
      unfold lorentzAction
      rw [← quad_congr, lorentz_transpose_mul_minkowskiMat]
      simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hsp_sq : ‖sp v‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [sp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hq2 : quad (minkowskiMat (d := 4)) v v = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 := by
      simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    linarith
  have hy_le : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
  have hv_comp : ∀ i : Fin 4, |v i| ≤ M * ‖y‖ := by
    intro i
    have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
    have hy1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
    have hle : |e2 i| + |e3 i| ≤ M := by
      have hs := Finset.single_le_sum (f := fun j : Fin 4 => |e2 j| + |e3 j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      dsimp only [M]; linarith
    calc |v i| = |y 0 * e2 i + y 1 * e3 i| := rfl
      _ ≤ |y 0| * |e2 i| + |y 1| * |e3 i| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ ‖y‖ * |e2 i| + ‖y‖ * |e3 i| :=
          add_le_add (mul_le_mul_of_nonneg_right hy0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hy1 (abs_nonneg _))
      _ = (|e2 i| + |e3 i|) * ‖y‖ := by ring
      _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg y)
  have hsp_v_le : ‖sp v‖ ≤ 3 * M * ‖y‖ := by
    have hsq : ‖sp v‖ ^ 2 ≤ (3 * M * ‖y‖) ^ 2 := by
      have h1 : ‖sp v‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [sp, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have c1 : v 1 ^ 2 ≤ (M * ‖y‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_comp 1) 2
      have c2 : v 2 ^ 2 ≤ (M * ‖y‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_comp 2) 2
      have c3 : v 3 ^ 2 ≤ (M * ‖y‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_comp 3) 2
      nlinarith [sq_nonneg (M * ‖y‖)]
    nlinarith [norm_nonneg (sp v), mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * M) (norm_nonneg y)]
  have hsum_le : ‖sp v‖ + |v 0| ≤ 4 * M * ‖y‖ := by linarith [hv_comp 0]
  have hdiff_v : 1 / (2 * (4 * M)) * ‖y‖ ≤ ‖sp v‖ - |v 0| := by
    rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hypos
    · rw [← hy0, mul_zero]
      have : |v 0| ^ 2 ≤ ‖sp v‖ ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      nlinarith [norm_nonneg (sp v), abs_nonneg (v 0)]
    · have hden_pos : 0 < ‖sp v‖ + |v 0| := by
        have hsq : 0 < ‖sp v‖ ^ 2 := by
          have : 0 < ‖y‖ ^ 2 := pow_pos hypos 2
          linarith [sq_nonneg (v 0)]
        have : 0 < ‖sp v‖ := by nlinarith [norm_nonneg (sp v)]
        linarith [abs_nonneg (v 0)]
      have hprod : (‖sp v‖ - |v 0|) * (‖sp v‖ + |v 0|) = y 0 ^ 2 + y 1 ^ 2 := by
        have : |v 0| ^ 2 = v 0 ^ 2 := sq_abs _
        nlinarith
      have hge : ‖y‖ ^ 2 ≤ (‖sp v‖ - |v 0|) * (4 * M * ‖y‖) := by
        have hnn : 0 ≤ ‖sp v‖ - |v 0| := by nlinarith
        calc ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := hy_le
          _ = (‖sp v‖ - |v 0|) * (‖sp v‖ + |v 0|) := hprod.symm
          _ ≤ (‖sp v‖ - |v 0|) * (4 * M * ‖y‖) := mul_le_mul_of_nonneg_left hsum_le hnn
      have hpos4 : 0 < 4 * M * ‖y‖ := by positivity
      have hdiv : ‖y‖ / (4 * M) ≤ ‖sp v‖ - |v 0| := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)]
        nlinarith
      have : 1 / (2 * (4 * M)) * ‖y‖ ≤ ‖y‖ / (4 * M) := by
        have : 0 ≤ ‖y‖ / (4 * M) := by positivity
        linarith [show 1 / (2 * (4 * M)) * ‖y‖ = (‖y‖ / (4 * M)) / 2 by ring]
      linarith
  have htri_sp : ‖sp v‖ - ‖sp w‖ ≤ ‖sp (w + v)‖ := by
    have h1 : sp v = sp (w + v) - sp w := by
      rw [hsp_add w v, add_sub_cancel_left]
    have h2 : ‖sp (w + v) - sp w‖ ≤ ‖sp (w + v)‖ + ‖sp w‖ := norm_sub_le _ _
    rw [← h1] at h2
    linarith
  have htri_0 : |(w + v) 0| ≤ |w 0| + |v 0| := abs_add_le (w 0) (v 0)
  have hpt : poincareEdgeParam g s y = w + v := hlin y
  change 1 / (2 * (4 * M)) * ‖y‖ - (‖sp w‖ + |w 0|) ≤
    ‖sp (poincareEdgeParam g s y)‖ - |poincareEdgeParam g s y 0|
  rw [hpt]
  linarith

private theorem hasCompactSupport_comp_poincareEdge {F : (Fin 4 → ℝ) → ℝ}
    (hsupp : HasCompactSupport F) (g : PoincareCover) (s : ℝ) :
    HasCompactSupport (fun y : Fin 2 → ℝ => F (poincareEdgeParam g s y)) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  set Λ := sl2c_to_lorentz g.2
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℝ)
    ((max R 0 + 1 + ‖lorentzAction Λ⁻¹ g.1‖ + ‖(![s, s, 0, 0] : Fin 4 → ℝ)‖) *
      (1 + ‖(Λ⁻¹).val.mulVecLin.toContinuousLinearMap‖))) ?_
  intro y hy
  rw [Function.mem_support] at hy
  have hmem := hR (subset_tsupport _ hy)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  let Linv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Λ⁻¹).val.mulVecLin.toContinuousLinearMap
  let M : ℝ := 1 + ‖Linv‖
  have hinv : lorentzAction Λ⁻¹ (poincareEdgeParam g s y) =
      stdEdgeParam s y + lorentzAction Λ⁻¹ g.1 := by
    unfold poincareEdgeParam lorentzAction
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val,
      inv_mul_cancel, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  have hy_le : ‖y‖ ≤ ‖stdEdgeParam s y‖ := by
    refine norm_fin2_le_of_coords (norm_nonneg _) ?_ ?_
    · simpa [stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm (stdEdgeParam s y) 2
    · simpa [stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm (stdEdgeParam s y) 3
  have h1 : ‖stdEdgeParam s y‖ ≤ ‖stdEdgeParam s y + lorentzAction Λ⁻¹ g.1‖ +
      ‖lorentzAction Λ⁻¹ g.1‖ := by
    simpa [add_sub_cancel_right] using
      norm_sub_le (stdEdgeParam s y + lorentzAction Λ⁻¹ g.1) (lorentzAction Λ⁻¹ g.1)
  have h2 : ‖stdEdgeParam s y + lorentzAction Λ⁻¹ g.1‖ ≤ M * ‖poincareEdgeParam g s y‖ := by
    rw [← hinv]
    calc ‖Linv (poincareEdgeParam g s y)‖ ≤ ‖Linv‖ * ‖poincareEdgeParam g s y‖ :=
          Linv.le_opNorm _
      _ ≤ M * ‖poincareEdgeParam g s y‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg Linv]
  have h3 : ‖poincareEdgeParam g s y‖ ≤ max R 0 := hmem.trans (le_max_left R 0)
  have h4 : M * ‖poincareEdgeParam g s y‖ ≤ M * max R 0 :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : ‖lorentzAction Λ⁻¹ g.1‖ ≤ ‖lorentzAction Λ⁻¹ g.1‖ * M :=
    le_mul_of_one_le_right (norm_nonneg _) hM1
  nlinarith [norm_nonneg (![s, s, 0, 0] : Fin 4 → ℝ)]

private theorem admissible_of_compactSupport {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x) (hsupp : HasCompactSupport h) :
    AdmissiblePerturbation h where
  smooth := hh
  symm := hsymm
  plane_deriv_decay := fun g s => by
    have hcomp_entry : ∀ a b : Fin 4, HasCompactSupport (fun x => h x a b) := fun a b =>
      hsupp.comp_left (g := fun M : Matrix (Fin 4) (Fin 4) ℝ => M a b) rfl
    have hcomp_pd : ∀ a b c : Fin 4, HasCompactSupport (pd c (fun x => h x a b)) := fun a b c => by
      have h1 : HasCompactSupport (fderiv ℝ (fun x => h x a b)) := (hcomp_entry a b).fderiv ℝ
      exact h1.comp_left (g := fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single c 1)) rfl
    have hcomp_pd2 : ∀ a b c d : Fin 4,
        HasCompactSupport (pd c (pd d (fun x => h x a b))) := fun a b c d => by
      have h1 : HasCompactSupport (fderiv ℝ (pd d (fun x => h x a b))) :=
        (hcomp_pd a b d).fderiv ℝ
      exact h1.comp_left (g := fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (Pi.single c 1)) rfl
    have hbd1 : ∀ a b c : Fin 4, ∃ C : ℝ, ∀ y : Fin 2 → ℝ,
        |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 := by
      intro a b c
      let F : (Fin 2 → ℝ) → ℝ := fun y =>
        (1 + ‖y‖) ^ 2 * |pd c (fun z => h z a b) (poincareEdgeParam g s y)|
      have hFs : HasCompactSupport F := by
        have hcs := hasCompactSupport_comp_poincareEdge (hcomp_pd a b c) g s
        exact (hcs.comp_left abs_zero).mul_left
      have hFc : Continuous F := by
        have hcd := (contDiffOn_univ.mp (smooth_pd isOpen_univ (hh a b) c)).continuous
        have hpe : Continuous (poincareEdgeParam g s) := by
          unfold poincareEdgeParam lorentzAction
          refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
            continuous_const
          refine continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact continuous_apply 0
            · exact continuous_apply 1
        exact ((continuous_const.add continuous_norm).pow 2).mul (hcd.comp hpe).abs
      obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hFs
      refine ⟨C, fun y => ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have hCy : F y ≤ C := (le_abs_self (F y)).trans (by simpa only [Real.norm_eq_abs] using hC y)
      dsimp only [F] at hCy
      linarith
    have hbd2 : ∀ a b c d : Fin 4, ∃ C : ℝ, ∀ y : Fin 2 → ℝ,
        |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := by
      intro a b c d
      let F : (Fin 2 → ℝ) → ℝ := fun y =>
        (1 + ‖y‖) ^ 3 * |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)|
      have hFs : HasCompactSupport F := by
        have hcs := hasCompactSupport_comp_poincareEdge (hcomp_pd2 a b c d) g s
        exact (hcs.comp_left abs_zero).mul_left
      have hFc : Continuous F := by
        have hcd := (contDiffOn_univ.mp
          (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hh a b) d) c)).continuous
        have hpe : Continuous (poincareEdgeParam g s) := by
          unfold poincareEdgeParam lorentzAction
          refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
            continuous_const
          refine continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact continuous_apply 0
            · exact continuous_apply 1
        exact ((continuous_const.add continuous_norm).pow 3).mul (hcd.comp hpe).abs
      obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hFs
      refine ⟨C, fun y => ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have hCy : F y ≤ C := (le_abs_self (F y)).trans (by simpa only [Real.norm_eq_abs] using hC y)
      dsimp only [F] at hCy
      linarith
    choose C1 hC1 using hbd1
    choose C2 hC2 using hbd2
    refine ⟨(∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, max (C1 a b c) 0) +
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, max (C2 a b c d) 0),
      fun y a b c d => ⟨?_, ?_⟩⟩
    · have hle : C1 a b c ≤ (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a' b' c') 0) +
          (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a' b' c' d') 0) := by
        have h1 : max (C1 a b c) 0 ≤ ∑ c' : Fin 4, max (C1 a b c') 0 :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ c)
        have h2 : ∑ c' : Fin 4, max (C1 a b c') 0 ≤
            ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a b' c') 0 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
            (Finset.mem_univ b)
        have h3 : ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a b' c') 0 ≤
            ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a' b' c') 0 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ a)
        have h4 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4,
            max (C2 a' b' c' d') 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
        linarith [le_max_left (C1 a b c) 0]
      exact (hC1 a b c y).trans (div_le_div_of_nonneg_right hle (by positivity))
    · have hle : C2 a b c d ≤ (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a' b' c') 0) +
          (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a' b' c' d') 0) := by
        have h0 : max (C2 a b c d) 0 ≤ ∑ d' : Fin 4, max (C2 a b c d') 0 :=
          Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ d)
        have h1 : ∑ d' : Fin 4, max (C2 a b c d') 0 ≤
            ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a b c' d') 0 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
            (Finset.mem_univ c)
        have h2 : ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a b c' d') 0 ≤
            ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a b' c' d') 0 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ b)
        have h3 : ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a b' c' d') 0 ≤
            ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, ∑ d' : Fin 4, max (C2 a' b' c' d') 0 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _)
            (Finset.mem_univ a)
        have h4 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c' : Fin 4, max (C1 a' b' c') 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => le_max_right _ _
        linarith [le_max_left (C2 a b c d) 0]
      exact (hC2 a b c d y).trans (div_le_div_of_nonneg_right hle (by positivity))
  ricci_null_hyperplane_integrable := fun g => by
    have hric_cont : Continuous (fun x =>
        quad (linRicciMatrix h x) (poincareNullDir g) (poincareNullDir g)) := by
      have hrc : ∀ b d : Fin 4, Continuous (fun x => linRicci h b d x) := fun b d => by
        have hfun : (fun x => linRicci h b d x) = fun x =>
            ∑ a : Fin 4, 1 / 2 * minkowskiMat a a *
              (pd a (pd b (fun y => h y d a)) x - pd a (pd a (fun y => h y d b)) x -
                pd d (pd b (fun y => h y a a)) x + pd d (pd a (fun y => h y a b)) x) := by
          ext x
          unfold linRicci
          exact Finset.sum_congr rfl fun a _ => linRiemann_formula isOpen_univ hh (mem_univ x) a b a d
        rw [hfun]
        have hp : ∀ u v i j, Continuous (pd u (pd v (fun y => h y i j))) := fun u v i j =>
          (contDiffOn_univ.mp (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hh i j) v) u)).continuous
        refine cont_sum Finset.univ fun a _ => continuous_const.mul ?_
        exact (((hp a b d a).sub (hp a a d b)).sub (hp d b a a)).add (hp d a a b)
      unfold quad linRicciMatrix
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
      have hrow : ∀ b : Fin 4, Continuous (fun x =>
          poincareNullDir g b *
            (linRicci h b 0 x * poincareNullDir g 0 + linRicci h b 1 x * poincareNullDir g 1 +
              linRicci h b 2 x * poincareNullDir g 2 + linRicci h b 3 x * poincareNullDir g 3)) :=
        fun b => continuous_const.mul
          ((((hrc b 0).mul continuous_const).add ((hrc b 1).mul continuous_const)).add
            ((hrc b 2).mul continuous_const) |>.add ((hrc b 3).mul continuous_const))
      exact (((hrow 0).add (hrow 1)).add (hrow 2)).add (hrow 3)
    have hric_supp : HasCompactSupport (fun x =>
        quad (linRicciMatrix h x) (poincareNullDir g) (poincareNullDir g)) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
      intro x hx
      by_contra hnot
      have hopen : IsOpen (tsupport h)ᶜ := isClosed_tsupport h |>.isOpen_compl
      have heq0 : ∀ y ∈ (tsupport h)ᶜ, ∀ a b, h y a b = 0 := fun y hy a b => by
        have : h y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [this]; rfl
      have hpd20 : ∀ u v a b, pd u (pd v (fun y => h y a b)) x = 0 := fun u v a b => by
        have h1 : pd v (fun y => h y a b) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          rw [pd_congr hopen (fun z hz => heq0 z hz a b) hy v, pd_const]
        rw [pd, h1.fderiv_eq]; exact pd_const 0 u
      have hric0 : linRicciMatrix h x = 0 := by
        ext b d
        simp only [linRicciMatrix, Matrix.of_apply, Matrix.zero_apply, linRicci]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [linRiemann_formula isOpen_univ hh (mem_univ x) a b a d,
          hpd20, hpd20, hpd20, hpd20]
        ring
      rw [Function.mem_support, hric0] at hx
      exact hx (by simp [quad])
    have hmap_cont : Continuous (fun z : ℝ × (Fin 2 → ℝ) => poincareEdgeParam g z.1 z.2) := by
      unfold poincareEdgeParam lorentzAction
      refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
        continuous_const
      refine continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst
        · exact (continuous_apply 0).comp continuous_snd
        · exact (continuous_apply 1).comp continuous_snd
    have hmap_supp : HasCompactSupport (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) := by
      obtain ⟨R, hR⟩ := hric_supp.isCompact.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
      set Λ := sl2c_to_lorentz g.2
      let Linv : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Λ⁻¹).val.mulVecLin.toContinuousLinearMap
      let M : ℝ := 1 + ‖Linv‖
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℝ × (Fin 2 → ℝ))
          (M * max R 0 + ‖lorentzAction Λ⁻¹ g.1‖)) ?_
      intro z hz
      rw [Function.mem_support] at hz
      have hmem := hR (subset_tsupport _ hz)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      have hinv : lorentzAction Λ⁻¹ (poincareEdgeParam g z.1 z.2) =
          stdEdgeParam z.1 z.2 + lorentzAction Λ⁻¹ g.1 := by
        unfold poincareEdgeParam lorentzAction
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val,
          inv_mul_cancel, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
      have hz_le : ‖z‖ ≤ ‖stdEdgeParam z.1 z.2‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · simpa [stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm (stdEdgeParam z.1 z.2) 0
        · refine norm_fin2_le_of_coords (norm_nonneg _) ?_ ?_
          · simpa [stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm (stdEdgeParam z.1 z.2) 2
          · simpa [stdEdgeParam, Real.norm_eq_abs] using norm_le_pi_norm (stdEdgeParam z.1 z.2) 3
      have h1 : ‖stdEdgeParam z.1 z.2‖ ≤ ‖stdEdgeParam z.1 z.2 + lorentzAction Λ⁻¹ g.1‖ +
          ‖lorentzAction Λ⁻¹ g.1‖ := by
        simpa [add_sub_cancel_right] using
          norm_sub_le (stdEdgeParam z.1 z.2 + lorentzAction Λ⁻¹ g.1) (lorentzAction Λ⁻¹ g.1)
      have h2 : ‖stdEdgeParam z.1 z.2 + lorentzAction Λ⁻¹ g.1‖ ≤ M * ‖poincareEdgeParam g z.1 z.2‖ := by
        rw [← hinv]
        calc ‖Linv (poincareEdgeParam g z.1 z.2)‖ ≤ ‖Linv‖ * ‖poincareEdgeParam g z.1 z.2‖ :=
              Linv.le_opNorm _
          _ ≤ M * ‖poincareEdgeParam g z.1 z.2‖ :=
              mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      have h3 : M * ‖poincareEdgeParam g z.1 z.2‖ ≤ M * max R 0 :=
        mul_le_mul_of_nonneg_left (hmem.trans (le_max_left R 0)) (by dsimp [M]; positivity)
      linarith
    exact (hric_cont.comp hmap_cont).integrable_of_hasCompactSupport hmap_supp

private def toClassicalParam : (Fin 4 → ℝ) →L[ℝ] ClassicalParameter :=
  (ContinuousLinearMap.proj (0 : Fin 4)).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 => ContinuousLinearMap.proj i.succ))

private theorem toClassicalParam_apply (x : Fin 4 → ℝ) :
    toClassicalParam x = (x 0, WithLp.toLp 2 ![x 1, x 2, x 3]) := by
  ext
  · rfl
  · rename_i i; fin_cases i <;> rfl

private theorem cutMassiveWave_eq_energyField (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) :
    cutMassiveWave m hm x = energyField m hm compactBumpSpatial (toClassicalParam x) := by
  rw [toClassicalParam_apply]; rfl

private theorem contDiff_cutMassiveWave (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ∞ (cutMassiveWave m hm) := by
  have heq : cutMassiveWave m hm =
      fun x => energyField m hm compactBumpSpatial (toClassicalParam x) :=
    funext (cutMassiveWave_eq_energyField m hm)
  rw [heq]
  exact (contDiff_energyField m hm compactBumpSpatial).comp toClassicalParam.contDiff

private theorem pd_cutMassiveWave (m : ℝ) (hm : 0 < m) (a : Fin 4) (x : Fin 4 → ℝ) :
    pd a (cutMassiveWave m hm) x =
      fieldJet m hm compactBumpSpatial (toClassicalParam (Pi.single a 1)) (toClassicalParam x) := by
  have heq : cutMassiveWave m hm =
      fun y => energyField m hm compactBumpSpatial (toClassicalParam y) :=
    funext (cutMassiveWave_eq_energyField m hm)
  rw [heq, pd]
  have hcomp : HasFDerivAt (fun y => energyField m hm compactBumpSpatial (toClassicalParam y))
      ((fderiv ℝ (energyField m hm compactBumpSpatial) (toClassicalParam x)).comp toClassicalParam) x :=
    (((contDiff_energyField m hm compactBumpSpatial).differentiable
      (by simp) (toClassicalParam x)).hasFDerivAt).comp x toClassicalParam.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private theorem pd2_cutMassiveWave (m : ℝ) (hm : 0 < m) (a b : Fin 4) (x : Fin 4 → ℝ) :
    pd a (pd b (cutMassiveWave m hm)) x =
      fieldHessian m hm compactBumpSpatial (toClassicalParam x)
        (toClassicalParam (Pi.single a 1)) (toClassicalParam (Pi.single b 1)) := by
  have h1 : pd b (cutMassiveWave m hm) =
      fun y => fieldJet m hm compactBumpSpatial (toClassicalParam (Pi.single b 1))
        (toClassicalParam y) := funext (pd_cutMassiveWave m hm b)
  rw [h1, pd]
  have hcomp : HasFDerivAt (fun y => fieldJet m hm compactBumpSpatial
        (toClassicalParam (Pi.single b 1)) (toClassicalParam y))
      ((fderiv ℝ (fieldJet m hm compactBumpSpatial (toClassicalParam (Pi.single b 1)))
        (toClassicalParam x)).comp toClassicalParam) x :=
    (((contDiff_fieldJet m hm compactBumpSpatial
      (toClassicalParam (Pi.single b 1))).differentiable
      (by simp) (toClassicalParam x)).hasFDerivAt).comp x toClassicalParam.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_fieldJet]

private theorem cutMassiveWave_kleinGordon (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) :
    flatDalembertian (cutMassiveWave m hm) x = (2 * Real.pi * m) ^ 2 * cutMassiveWave m hm x := by
  unfold flatDalembertian
  simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
    pd2_cutMassiveWave m hm]
  have h0 : toClassicalParam (Pi.single (0 : Fin 4) 1) = timeDirection := by
    rw [toClassicalParam_apply]; ext
    · simp [timeDirection]
    · rename_i i; fin_cases i <;> simp [timeDirection]
  have h1 : toClassicalParam (Pi.single (1 : Fin 4) 1) = spaceDirection 0 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have h2 : toClassicalParam (Pi.single (2 : Fin 4) 1) = spaceDirection 1 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have h3 : toClassicalParam (Pi.single (3 : Fin 4) 1) = spaceDirection 2 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have hkg := fieldHessian_kleinGordon m hm compactBumpSpatial (toClassicalParam x)
  simp only [Fin.sum_univ_three] at hkg
  rw [h0, h1, h2, h3, cutMassiveWave_eq_energyField m hm x]
  norm_num
  linarith

private theorem compactBumpSpatial_zero_eq_one : compactBumpSpatial 0 = 1 := by
  let b : ContDiffBump (0 : Momentum) := ⟨1, 2, by norm_num, by norm_num⟩
  exact b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])

private theorem compactBumpSpatial_eq_zero_of_norm_ge_two {p : Momentum} (hp : 2 ≤ ‖p‖) :
    compactBumpSpatial p = 0 := by
  let b : ContDiffBump (0 : Momentum) := ⟨1, 2, by norm_num, by norm_num⟩
  exact b.zero_of_le_dist (by simpa [b, dist_zero_right] using hp)

private theorem cutMassiveWave_eq_zero_of_outside_cone (m : ℝ) (hm : 0 < m)
    {x : Fin 4 → ℝ}
    (hx : 2 + |x 0| < ‖(WithLp.toLp 2 ![x 1, x 2, x 3] : Momentum)‖) :
    cutMassiveWave m hm x = 0 := by
  unfold cutMassiveWave
  refine classicalSolution_eq_zero_of_initial_closedBall m hm compactBumpSpatial (x 0)
    (WithLp.toLp 2 ![x 1, x 2, x 3]) fun y hy => ?_
  apply compactBumpSpatial_eq_zero_of_norm_ge_two
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have htri := norm_sub_norm_le (WithLp.toLp 2 ![x 1, x 2, x 3] : Momentum) y
  rw [norm_sub_rev] at htri
  linarith

private theorem cutMassiveWave_hasCompactSupport_on_edge (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) :
    HasCompactSupport (fun y : Fin 2 → ℝ => cutMassiveWave m hm (poincareEdgeParam g s y)) := by
  obtain ⟨c, B, hc, hbd⟩ := poincareEdgeParam_spacelike_lower_bound g s
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin 2 → ℝ) ((2 + B + 1) / c)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hmul : 2 + B + 1 < c * ‖y‖ := by
    have := (div_lt_iff₀ hc).mp hgt
    linarith
  have hcone : 2 + |poincareEdgeParam g s y 0| <
      ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
        poincareEdgeParam g s y 3] : Momentum)‖ := by
    linarith [hbd y]
  exact hy (cutMassiveWave_eq_zero_of_outside_cone m hm hcone)

private theorem cutMassiveWave_zero_slice (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) (hx0 : x 0 = 0) :
    cutMassiveWave m hm x = 0 := by
  unfold cutMassiveWave
  rw [hx0, classicalSolution_zero]

private theorem pd_cutMassiveWave_zero_slice (m : ℝ) (hm : 0 < m) (x : Fin 4 → ℝ) (hx0 : x 0 = 0) :
    pd 0 (cutMassiveWave m hm) x =
      2 * Real.pi * compactBumpSpatial (WithLp.toLp 2 ![x 1, x 2, x 3]) ∧
    pd 1 (cutMassiveWave m hm) x = 0 ∧
    pd 2 (cutMassiveWave m hm) x = 0 ∧
    pd 3 (cutMassiveWave m hm) x = 0 := by
  have h0 : toClassicalParam (Pi.single (0 : Fin 4) 1) = timeDirection := by
    rw [toClassicalParam_apply]; ext
    · simp [timeDirection]
    · rename_i i; fin_cases i <;> simp [timeDirection]
  have h1 : toClassicalParam (Pi.single (1 : Fin 4) 1) = spaceDirection 0 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have h2 : toClassicalParam (Pi.single (2 : Fin 4) 1) = spaceDirection 1 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have h3 : toClassicalParam (Pi.single (3 : Fin 4) 1) = spaceDirection 2 := by
    rw [toClassicalParam_apply]; ext
    · simp [spaceDirection]
    · rename_i i; fin_cases i <;> simp [spaceDirection]
  have hpt : toClassicalParam x = (0, WithLp.toLp 2 ![x 1, x 2, x 3]) := by
    rw [toClassicalParam_apply, hx0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pd_cutMassiveWave, h0, hpt, fieldJet_time_zero]
  · rw [pd_cutMassiveWave, h1, hpt, fieldJet_spatial_zero]
  · rw [pd_cutMassiveWave, h2, hpt, fieldJet_spatial_zero]
  · rw [pd_cutMassiveWave, h3, hpt, fieldJet_spatial_zero]

private theorem deriv_deriv_sq_cutMassiveWave_zero (m : ℝ) (hm : 0 < m) (y : Fin 2 → ℝ) :
    deriv (deriv (fun τ : ℝ => (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2)) 0 =
      8 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2 := by
  let f : ℝ → ℝ := fun τ => cutMassiveWave m hm (stdEdgeParam τ y)
  have hf : ContDiff ℝ ∞ f := by
    have hcd := contDiff_cutMassiveWave m hm
    have hγ : ContDiff ℝ ∞ (fun τ : ℝ => stdEdgeParam τ y) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_id
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    exact hcd.comp hγ
  have hf0 : f 0 = 0 := cutMassiveWave_zero_slice m hm (stdEdgeParam 0 y) rfl
  have hdf0 : deriv f 0 = 2 * Real.pi * compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1]) := by
    rw [(hasDerivAt_stdEdge (contDiff_cutMassiveWave m hm) y 0).deriv, nullDeriv]
    obtain ⟨hp0, hp1, -, -⟩ := pd_cutMassiveWave_zero_slice m hm (stdEdgeParam 0 y) rfl
    rw [hp0, hp1, add_zero]
    rfl
  have h1 : deriv (fun τ => (f τ) ^ 2) = fun τ => 2 * f τ * deriv f τ := by
    ext τ
    have hd := (hf.differentiable (by simp) τ).hasDerivAt
    have hsq : HasDerivAt (fun u => (f u) ^ 2) (2 * f τ ^ (2 - 1) * deriv f τ) τ := hd.pow 2
    rw [hsq.deriv]; ring
  have h2 : HasDerivAt (fun τ => 2 * f τ * deriv f τ)
      (2 * deriv f 0 * deriv f 0 + 2 * f 0 * deriv (deriv f) 0) 0 := by
    have hd1 := (hf.differentiable (by simp) 0).hasDerivAt
    have hd2 := ((contDiff_deriv_infty hf).differentiable (by simp) 0).hasDerivAt
    have hmul := (hd1.const_mul 2).mul hd2
    refine hmul.congr_deriv ?_
    ring
  change deriv (deriv (fun τ => (f τ) ^ 2)) 0 = _
  rw [h1, h2.deriv, hf0, hdf0]
  ring

private theorem cutMassiveWave_stress_and_sq_integrable (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) :
    let φ := cutMassiveWave m hm
    let M := 2 * Real.pi * m
    Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s) := by
  intro φ M
  have hφ : ContDiff ℝ ∞ φ := contDiff_cutMassiveWave m hm
  obtain ⟨c, B, hc, hbd⟩ := poincareEdgeParam_spacelike_lower_bound g s
  have hpe_cont : Continuous (poincareEdgeParam g s) := by
    unfold poincareEdgeParam lorentzAction
    refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
      continuous_const
    refine continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
  have hzero_outside : ∀ y : Fin 2 → ℝ, (2 + B + 1) / c < ‖y‖ →
      ∀ a b : Fin 4,
        pd a φ (poincareEdgeParam g s y) = 0 ∧
        pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y) = 0 := by
    intro y hy a b
    have hcone : 2 + |poincareEdgeParam g s y 0| <
        ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
          poincareEdgeParam g s y 3] : Momentum)‖ := by
      have := (div_lt_iff₀ hc).mp hy
      linarith [hbd y]
    let U : Set (Fin 4 → ℝ) := {z | 2 + |z 0| < ‖(WithLp.toLp 2 ![z 1, z 2, z 3] : Momentum)‖}
    have hUopen : IsOpen U := by
      refine isOpen_lt (continuous_const.add (continuous_apply 0).abs) ?_
      exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_apply 3))
    have hφU : ∀ z ∈ U, φ z = 0 := fun z hz => cutMassiveWave_eq_zero_of_outside_cone m hm hz
    have hφ2U : ∀ z ∈ U, (φ z) ^ 2 = 0 := fun z hz => by rw [hφU z hz]; ring
    constructor
    · rw [pd_congr hUopen hφU hcone a, pd_const]
    · have h1 : pd b (fun z => (φ z) ^ 2) =ᶠ[𝓝 (poincareEdgeParam g s y)] fun _ => 0 := by
        filter_upwards [hUopen.mem_nhds hcone] with z hz
        rw [pd_congr hUopen hφ2U hz b, pd_const]
      rw [pd, h1.fderiv_eq]; exact pd_const 0 a
  constructor
  · have heq : (fun y : Fin 2 → ℝ =>
        quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) =
        fun y => (∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g s y)) ^ 2 :=
      funext fun y => quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir g)
    rw [heq]
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        (∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g s y)) ^ 2) :=
      (cont_sum Finset.univ fun a _ => continuous_const.mul
        ((contDiffOn_univ.mp (smooth_pd isOpen_univ hφ.contDiffOn a)).continuous.comp hpe_cont)).pow 2
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        (∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g s y)) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) ((2 + B + 1) / c)) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hz : ∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g s y) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [(hzero_outside y hgt a 0).1, mul_zero]
      rw [hz] at hy; simp at hy
    exact hcont.integrable_of_hasCompactSupport hcs
  · have heq : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s) =
        fun y => ∑ a : Fin 4, ∑ b : Fin 4,
          poincareNullDir g a * poincareNullDir g b *
            pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y) :=
      funext fun y => deriv_deriv_poincareEdge (hφ.pow 2) g y s
    rw [heq]
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          poincareNullDir g a * poincareNullDir g b *
            pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y)) :=
      cont_sum Finset.univ fun a _ =>
        cont_sum Finset.univ fun b _ =>
          continuous_const.mul
            ((contDiffOn_univ.mp
              (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hφ.pow 2).contDiffOn b) a)).continuous.comp
              hpe_cont)
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          poincareNullDir g a * poincareNullDir g b *
            pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) ((2 + B + 1) / c)) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hz : ∑ a : Fin 4, ∑ b : Fin 4,
          poincareNullDir g a * poincareNullDir g b *
            pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [(hzero_outside y hgt a b).2, mul_zero]
      exact hy hz
    exact hcont.integrable_of_hasCompactSupport hcs

private def pdC (a : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single a 1)

private theorem pdC_contDiff (a : Fin 4) {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pdC a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem pdC_const (a : Fin 4) (c : ℂ) (x : Fin 4 → ℝ) :
    pdC a (fun _ => c) x = 0 := by
  simp [pdC]

private theorem pdC_add (a : Fin 4) {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdC a (fun y => f y + g y) x = pdC a f x + pdC a g x := by
  have hd : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.fun_add hg.hasFDerivAt
  rw [pdC, hd.fderiv]
  rfl

private theorem pdC_sub (a : Fin 4) {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdC a (fun y => f y - g y) x = pdC a f x - pdC a g x := by
  have hd : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.fun_sub hg.hasFDerivAt
  rw [pdC, hd.fderiv]
  rfl

private theorem pdC_const_mul (a : Fin 4) (c : ℂ) {f : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pdC a (fun y => c * f y) x = c * pdC a f x := by
  have hd : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [pdC, hd.fderiv]
  simp [pdC]

private theorem pdC_mul (a : Fin 4) {f g : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pdC a (fun y => f y * g y) x = pdC a f x * g x + f x * pdC a g x := by
  have hd : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  rw [pdC, hd.fderiv]
  simp [pdC, smul_eq_mul]
  ring

private theorem pdC_eq_deriv_along {f : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (a : Fin 4) {v : ℂ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single a 1 : Fin 4 → ℝ))) v 0) :
    pdC a f x = v := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • (Pi.single a 1 : Fin 4 → ℝ)) (Pi.single a 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single a 1 : Fin 4 → ℝ)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • (Pi.single a 1 : Fin 4 → ℝ))) (pdC a f x) 0 :=
    hf0.comp_hasDerivAt 0 hγ
  exact hcomp.unique hd

private theorem pd_re_eq_pdC_re (a : Fin 4) {f : (Fin 4 → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (x : Fin 4 → ℝ) :
    pd a (fun y => (f y).re) x = (pdC a f x).re := by
  have hcomp : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    (Complex.reCLM.hasFDerivAt).comp x (hf.differentiable (by simp) x).hasFDerivAt
  rw [pd, hcomp.fderiv]
  rfl

private def hertzQ (x : Fin 4 → ℝ) : ℂ :=
  -((x 0 : ℂ) + Complex.I) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2

private theorem hertzQ_re (x : Fin 4 → ℝ) :
    (hertzQ x).re = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2 + 1 := by
  unfold hertzQ
  simp only [Complex.add_re, Complex.neg_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
  ring

private theorem hertzQ_im (x : Fin 4 → ℝ) :
    (hertzQ x).im = -(2 * x 0) := by
  unfold hertzQ
  simp only [Complex.add_im, Complex.neg_im, sq, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re]
  ring

private theorem hertzQ_normSq_ge_one (x : Fin 4 → ℝ) :
    1 ≤ Complex.normSq (hertzQ x) := by
  rw [Complex.normSq_apply, hertzQ_re, hertzQ_im]
  nlinarith [sq_nonneg (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 0 ^ 2),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem hertzQ_ne_zero (x : Fin 4 → ℝ) : hertzQ x ≠ 0 := by
  intro h0
  have h1 := hertzQ_normSq_ge_one x
  rw [h0, map_zero] at h1
  linarith

private theorem hertzQ_norm_ge_one (x : Fin 4 → ℝ) : 1 ≤ ‖hertzQ x‖ := by
  have h1 := hertzQ_normSq_ge_one x
  rw [← Complex.sq_norm] at h1
  nlinarith [norm_nonneg (hertzQ x)]

private theorem hertzQ_contDiff : ContDiff ℝ ∞ hertzQ := by
  unfold hertzQ
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (x i : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  exact (((((hp 0).add contDiff_const).pow 2).neg.add ((hp 1).pow 2)).add ((hp 2).pow 2)).add
    ((hp 3).pow 2)

private def hertzQInv (x : Fin 4 → ℝ) : ℂ := (hertzQ x)⁻¹

private def hertzQRatio (P : (Fin 4 → ℝ) → ℂ) (m : ℕ) (x : Fin 4 → ℝ) : ℂ :=
  P x / (hertzQ x) ^ (m + 1)

private theorem hertzScalar_eq_inv_re (x : Fin 4 → ℝ) :
    hertzScalar x = (hertzQInv x).re := by
  unfold hertzQInv
  rw [Complex.inv_re, Complex.normSq_apply, hertzQ_re, hertzQ_im]
  unfold hertzScalar
  ring

private theorem pdC_hertzQ (a : Fin 4) (x : Fin 4 → ℝ) :
    pdC a hertzQ x =
      (2 * minkowskiMat (d := 4) a a : ℝ) * ((x a : ℂ) + if a = 0 then Complex.I else 0) := by
  refine pdC_eq_deriv_along a (hertzQ_contDiff.differentiable (by simp) x) ?_
  have hcoord : ∀ b : Fin 4,
      HasDerivAt (fun t : ℝ => (((x + t • (Pi.single a 1 : Fin 4 → ℝ)) b : ℝ) : ℂ))
        (if b = a then (1 : ℂ) else 0) 0 := by
    intro b
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_coord_along x a b)
    refine hc.congr_deriv ?_
    split_ifs <;> simp
  have h0 := (((hcoord 0).add_const Complex.I).pow 2).neg
  have h1 := (hcoord 1).pow 2
  have h2 := (hcoord 2).pow 2
  have h3 := (hcoord 3).pow 2
  have hall := ((h0.add h1).add h2).add h3
  refine hall.congr_deriv ?_
  fin_cases a <;> simp [minkowskiMat, minkowskiDiag]

private theorem pdC_pdC_hertzQ (a b : Fin 4) (x : Fin 4 → ℝ) :
    pdC a (pdC b hertzQ) x =
      if a = b then (2 * minkowskiMat (d := 4) b b : ℝ) else 0 := by
  have hfun : pdC b hertzQ =
      fun y => (2 * minkowskiMat (d := 4) b b : ℝ) *
        ((y b : ℂ) + if b = 0 then Complex.I else 0) := funext (pdC_hertzQ b)
  rw [hfun]
  have hcd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ =>
      (2 * minkowskiMat (d := 4) b b : ℝ) * ((y b : ℂ) + if b = 0 then Complex.I else 0)) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).add contDiff_const)
  refine pdC_eq_deriv_along a (hcd.differentiable (by simp) x) ?_
  have hc := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_coord_along x a b)).add_const
    (if b = 0 then Complex.I else 0)).const_mul ((2 * minkowskiMat (d := 4) b b : ℝ) : ℂ)
  refine hc.congr_deriv ?_
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

private theorem hertzScalar_smooth_and_wave_aux :
    ContDiff ℝ ∞ hertzScalar ∧ (∀ x : Fin 4 → ℝ, flatDalembertian hertzScalar x = 0) := by
  have hinv_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (hertzQ x)⁻¹) :=
    hertzQ_contDiff.inv hertzQ_ne_zero
  have hs_eq : hertzScalar = fun x => ((hertzQ x)⁻¹).re := funext hertzScalar_eq_inv_re
  have hs_cd : ContDiff ℝ ∞ hertzScalar := by
    rw [hs_eq]
    exact Complex.reCLM.contDiff.comp hinv_cd
  refine ⟨hs_cd, fun x => ?_⟩
  have hpd1 : ∀ a : Fin 4, pdC a (fun y => (hertzQ y)⁻¹) =
      fun y => -(pdC a hertzQ y) / (hertzQ y) ^ 2 := by
    intro a
    ext y
    have hq : HasFDerivAt hertzQ (fderiv ℝ hertzQ y) y :=
      (hertzQ_contDiff.differentiable (by simp) y).hasFDerivAt
    have hd : HasFDerivAt (fun z => (hertzQ z)⁻¹)
        ((-(hertzQ y ^ 2)⁻¹) • fderiv ℝ hertzQ y) y :=
      (hasDerivAt_inv (hertzQ_ne_zero y)).comp_hasFDerivAt y hq
    rw [pdC, hd.fderiv]
    simp [pdC, div_eq_mul_inv, mul_comm]
  have hpd2 : ∀ a : Fin 4, pdC a (pdC a (fun y => (hertzQ y)⁻¹)) x =
      -(pdC a (pdC a hertzQ) x) / (hertzQ x) ^ 2 +
        2 * (pdC a hertzQ x) ^ 2 / (hertzQ x) ^ 3 := by
    intro a
    rw [hpd1 a]
    have hq_fd : HasFDerivAt hertzQ (fderiv ℝ hertzQ x) x :=
      (hertzQ_contDiff.differentiable (by simp) x).hasFDerivAt
    have hd_num : HasFDerivAt (fun y => -(pdC a hertzQ y))
        (-(fderiv ℝ (pdC a hertzQ) x)) x :=
      ((pdC_contDiff a hertzQ_contDiff).differentiable (by simp) x).hasFDerivAt.neg
    have hd_pow : HasFDerivAt (fun y => (hertzQ y) ^ 2)
        ((((2 : ℕ) : ℂ) * (hertzQ x) ^ (2 - 1)) • fderiv ℝ hertzQ x) x :=
      (hasDerivAt_pow 2 (hertzQ x)).comp_hasFDerivAt x hq_fd
    have hd_inv : HasFDerivAt (fun y => ((hertzQ y) ^ 2)⁻¹)
        ((-(((hertzQ x) ^ 2) ^ 2)⁻¹) •
          ((((2 : ℕ) : ℂ) * (hertzQ x) ^ (2 - 1)) • fderiv ℝ hertzQ x)) x :=
      (hasDerivAt_inv (pow_ne_zero 2 (hertzQ_ne_zero x))).comp_hasFDerivAt x hd_pow
    have hd := hd_num.fun_mul hd_inv
    have hdiv_eq : (fun y => -(pdC a hertzQ y) / (hertzQ y) ^ 2) =
        fun y => -(pdC a hertzQ y) * ((hertzQ y) ^ 2)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [hdiv_eq, pdC, hd.fderiv]
    change -(pdC a hertzQ x) * (-((hertzQ x ^ 2) ^ 2)⁻¹ * (((2 : ℕ) : ℂ) * hertzQ x ^ (2 - 1) *
        pdC a hertzQ x)) + (hertzQ x ^ 2)⁻¹ * -(pdC a (pdC a hertzQ) x) = _
    have hqne := hertzQ_ne_zero x
    norm_num
    field_simp [hqne]
    ring
  have hsumC : ∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
      pdC a (pdC a (fun y => (hertzQ y)⁻¹)) x = 0 := by
    simp only [hpd2, pdC_pdC_hertzQ, ite_true, pdC_hertzQ, Fin.sum_univ_four,
      minkowskiMat, Matrix.of_apply, minkowskiDiag]
    norm_num
    have hqne := hertzQ_ne_zero x
    unfold hertzQ
    field_simp [hqne]
    ring
  unfold flatDalembertian
  have hre : ∀ a : Fin 4, pd a (pd a hertzScalar) x =
      (pdC a (pdC a (fun y => (hertzQ y)⁻¹)) x).re := by
    intro a
    have h1 : pd a hertzScalar = fun y => (pdC a (fun z => (hertzQ z)⁻¹) y).re := by
      ext y; rw [hs_eq]; exact pd_re_eq_pdC_re a hinv_cd y
    rw [h1]
    exact pd_re_eq_pdC_re a (pdC_contDiff a hinv_cd) x
  simp only [hre]
  have hcre : (∑ a : Fin 4, (minkowskiMat (d := 4) a a : ℂ) *
      pdC a (pdC a (fun y => (hertzQ y)⁻¹)) x).re =
      ∑ a : Fin 4, minkowskiMat (d := 4) a a *
        (pdC a (pdC a (fun y => (hertzQ y)⁻¹)) x).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Complex.mul_re]
  rw [← hcre, hsumC, Complex.zero_re]

private def PolyDeg : ℕ → ((Fin 4 → ℝ) → ℂ) → Prop
  | 0, P => ∃ c : ℂ, P = fun _ => c
  | d + 1, P => ContDiff ℝ ∞ P ∧
      (∃ C : ℝ, ∀ x : Fin 4 → ℝ, ‖P x‖ ≤ C * (1 + ‖x‖) ^ (d + 1)) ∧
      ∀ a : Fin 4, PolyDeg d (pdC a P)

private theorem PolyDeg_contDiff {d : ℕ} {P : (Fin 4 → ℝ) → ℂ} (h : PolyDeg d P) :
    ContDiff ℝ ∞ P := by
  cases d with
  | zero => rcases h with ⟨c, rfl⟩; exact contDiff_const
  | succ d => exact h.1

private theorem PolyDeg_bound {d : ℕ} {P : (Fin 4 → ℝ) → ℂ} (h : PolyDeg d P) :
    ∃ C : ℝ, ∀ x : Fin 4 → ℝ, ‖P x‖ ≤ C * (1 + ‖x‖) ^ d := by
  cases d with
  | zero => rcases h with ⟨c, rfl⟩; exact ⟨‖c‖, fun x => by simp⟩
  | succ d => exact h.2.1

private theorem PolyDeg_const_mul {d : ℕ} (c : ℂ) {P : (Fin 4 → ℝ) → ℂ} (h : PolyDeg d P) :
    PolyDeg d (fun x => c * P x) := by
  induction d generalizing P with
  | zero =>
    rcases h with ⟨c₀, rfl⟩
    exact ⟨c * c₀, rfl⟩
  | succ d ih =>
    obtain ⟨hcd, ⟨C, hC⟩, hpd⟩ := h
    refine ⟨contDiff_const.mul hcd, ⟨‖c‖ * max C 0, fun x => ?_⟩, fun a => ?_⟩
    · rw [norm_mul]
      calc ‖c‖ * ‖P x‖ ≤ ‖c‖ * (C * (1 + ‖x‖) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
        _ ≤ ‖c‖ * (max C 0 * (1 + ‖x‖) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)) (norm_nonneg c)
        _ = ‖c‖ * max C 0 * (1 + ‖x‖) ^ (d + 1) := by ring
    · have heq : pdC a (fun x => c * P x) = fun x => c * pdC a P x :=
        funext fun x => pdC_const_mul a c (hcd.differentiable (by simp) x)
      rw [heq]
      exact ih (hpd a)

private theorem PolyDeg_add {d : ℕ} {P₁ P₂ : (Fin 4 → ℝ) → ℂ}
    (h₁ : PolyDeg d P₁) (h₂ : PolyDeg d P₂) :
    PolyDeg d (fun x => P₁ x + P₂ x) := by
  induction d generalizing P₁ P₂ with
  | zero =>
    rcases h₁ with ⟨c₁, rfl⟩
    rcases h₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, rfl⟩
  | succ d ih =>
    obtain ⟨hcd₁, ⟨C₁, hC₁⟩, hpd₁⟩ := h₁
    obtain ⟨hcd₂, ⟨C₂, hC₂⟩, hpd₂⟩ := h₂
    refine ⟨hcd₁.add hcd₂, ⟨C₁ + C₂, fun x => ?_⟩, fun a => ?_⟩
    · calc ‖P₁ x + P₂ x‖ ≤ ‖P₁ x‖ + ‖P₂ x‖ := norm_add_le _ _
        _ ≤ C₁ * (1 + ‖x‖) ^ (d + 1) + C₂ * (1 + ‖x‖) ^ (d + 1) := add_le_add (hC₁ x) (hC₂ x)
        _ = (C₁ + C₂) * (1 + ‖x‖) ^ (d + 1) := by ring
    · have heq : pdC a (fun x => P₁ x + P₂ x) = fun x => pdC a P₁ x + pdC a P₂ x :=
        funext fun x => pdC_add a (hcd₁.differentiable (by simp) x) (hcd₂.differentiable (by simp) x)
      rw [heq]
      exact ih (hpd₁ a) (hpd₂ a)

private theorem PolyDeg_sub {d : ℕ} {P₁ P₂ : (Fin 4 → ℝ) → ℂ}
    (h₁ : PolyDeg d P₁) (h₂ : PolyDeg d P₂) :
    PolyDeg d (fun x => P₁ x - P₂ x) := by
  have heq : (fun x => P₁ x - P₂ x) = fun x => P₁ x + (-1 : ℂ) * P₂ x := by
    ext x; ring
  rw [heq]
  exact PolyDeg_add h₁ (PolyDeg_const_mul (-1) h₂)

private theorem PolyDeg_succ {d : ℕ} {P : (Fin 4 → ℝ) → ℂ} (h : PolyDeg d P) :
    PolyDeg (d + 1) P := by
  induction d generalizing P with
  | zero =>
    rcases h with ⟨c, rfl⟩
    refine ⟨contDiff_const, ⟨‖c‖, fun x => ?_⟩, fun a => ⟨0, funext fun x => pdC_const a c x⟩⟩
    rw [pow_one]
    exact le_mul_of_one_le_right (norm_nonneg c) (by linarith [norm_nonneg x])
  | succ d ih =>
    obtain ⟨hcd, ⟨C, hC⟩, hpd⟩ := h
    refine ⟨hcd, ⟨max C 0, fun x => ?_⟩, fun a => ih (hpd a)⟩
    have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpow : (1 + ‖x‖) ^ (d + 1) ≤ (1 + ‖x‖) ^ (d + 2) :=
      pow_le_pow_right₀ h1 (Nat.le_succ _)
    calc ‖P x‖ ≤ C * (1 + ‖x‖) ^ (d + 1) := hC x
      _ ≤ max C 0 * (1 + ‖x‖) ^ (d + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * (1 + ‖x‖) ^ (d + 2) :=
          mul_le_mul_of_nonneg_left hpow (le_max_right C 0)

private theorem PolyDeg_mul {d₁ d₂ : ℕ} {P₁ P₂ : (Fin 4 → ℝ) → ℂ}
    (h₁ : PolyDeg d₁ P₁) (h₂ : PolyDeg d₂ P₂) :
    PolyDeg (d₁ + d₂) (fun x => P₁ x * P₂ x) := by
  induction d₁ generalizing d₂ P₁ P₂ with
  | zero =>
    rcases h₁ with ⟨c, rfl⟩
    simpa only [zero_add] using PolyDeg_const_mul c h₂
  | succ d₁ ih₁ =>
    induction d₂ generalizing P₁ P₂ with
    | zero =>
      rcases h₂ with ⟨c, rfl⟩
      have heq : (fun x => P₁ x * c) = fun x => c * P₁ x := funext fun x => mul_comm _ _
      rw [heq]
      simpa only [add_zero] using PolyDeg_const_mul c h₁
    | succ d₂ ih₂ =>
      obtain ⟨hcd₁, ⟨C₁, hC₁⟩, hpd₁⟩ := h₁
      obtain ⟨hcd₂, ⟨C₂, hC₂⟩, hpd₂⟩ := h₂
      have heq_deg : d₁ + 1 + (d₂ + 1) = (d₁ + d₂ + 1) + 1 := by omega
      rw [heq_deg]
      refine ⟨hcd₁.mul hcd₂, ⟨max C₁ 0 * max C₂ 0, fun x => ?_⟩, fun a => ?_⟩
      · rw [norm_mul]
        have b1 : ‖P₁ x‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ (d₁ + 1) :=
          (hC₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have b2 : ‖P₂ x‖ ≤ max C₂ 0 * (1 + ‖x‖) ^ (d₂ + 1) :=
          (hC₂ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc ‖P₁ x‖ * ‖P₂ x‖
            ≤ (max C₁ 0 * (1 + ‖x‖) ^ (d₁ + 1)) * (max C₂ 0 * (1 + ‖x‖) ^ (d₂ + 1)) :=
              mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
          _ = max C₁ 0 * max C₂ 0 * ((1 + ‖x‖) ^ (d₁ + 1) * (1 + ‖x‖) ^ (d₂ + 1)) := by ring
          _ = max C₁ 0 * max C₂ 0 * (1 + ‖x‖) ^ ((d₁ + d₂ + 1) + 1) := by
              rw [← pow_add, show d₁ + 1 + (d₂ + 1) = d₁ + d₂ + 1 + 1 by omega]
      · have hmul_pd : pdC a (fun x => P₁ x * P₂ x) =
            fun x => pdC a P₁ x * P₂ x + P₁ x * pdC a P₂ x :=
          funext fun x => pdC_mul a (hcd₁.differentiable (by simp) x)
            (hcd₂.differentiable (by simp) x)
        rw [hmul_pd]
        have hleft : PolyDeg (d₁ + d₂ + 1) (fun x => pdC a P₁ x * P₂ x) := by
          have h2' : PolyDeg (d₂ + 1) P₂ := ⟨hcd₂, ⟨C₂, hC₂⟩, hpd₂⟩
          have := ih₁ (hpd₁ a) h2'
          rwa [show d₁ + (d₂ + 1) = d₁ + d₂ + 1 by omega] at this
        have hright : PolyDeg (d₁ + d₂ + 1) (fun x => P₁ x * pdC a P₂ x) := by
          have h1' : PolyDeg (d₁ + 1) P₁ := ⟨hcd₁, ⟨C₁, hC₁⟩, hpd₁⟩
          have := ih₂ h1' (hpd₂ a)
          rwa [show d₁ + 1 + d₂ = d₁ + d₂ + 1 by omega] at this
        exact PolyDeg_add hleft hright

private theorem PolyDeg_coord (i : Fin 4) :
    PolyDeg 1 (fun x : Fin 4 → ℝ => (x i : ℂ)) := by
  have hcd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (x i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  refine ⟨hcd, ⟨1, fun x => ?_⟩, fun a => ?_⟩
  · rw [pow_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith
  · refine ⟨if i = a then 1 else 0, funext fun x => ?_⟩
    refine pdC_eq_deriv_along a (hcd.differentiable (by simp) x) ?_
    have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_coord_along x a i)
    refine hc.congr_deriv ?_
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]

private theorem PolyDeg_hertzQ : PolyDeg 2 hertzQ := by
  have hc0 : PolyDeg 1 (fun x : Fin 4 → ℝ => (x 0 : ℂ) + Complex.I) :=
    PolyDeg_add (PolyDeg_coord 0) (PolyDeg_succ ⟨Complex.I, rfl⟩)
  have hsq : ∀ (f : (Fin 4 → ℝ) → ℂ), PolyDeg 1 f → PolyDeg 2 (fun x => f x ^ 2) := fun f hf => by
    simpa only [sq] using PolyDeg_mul hf hf
  have h0 : PolyDeg 2 (fun x : Fin 4 → ℝ => -(((x 0 : ℂ) + Complex.I) ^ 2)) := by
    have := PolyDeg_const_mul (-1) (hsq _ hc0)
    simpa only [neg_one_mul] using this
  exact PolyDeg_add (PolyDeg_add (PolyDeg_add h0 (hsq _ (PolyDeg_coord 1)))
    (hsq _ (PolyDeg_coord 2))) (hsq _ (PolyDeg_coord 3))

private theorem PolyDeg_pdC_hertzQ (a : Fin 4) : PolyDeg 1 (pdC a hertzQ) :=
  PolyDeg_hertzQ.2.2 a

private theorem hertzQ_norm_plane_lower_bound (g : PoincareCover) (s : ℝ) :
    ∃ c > 0, ∀ y : Fin 2 → ℝ, c * (1 + ‖y‖) ^ 2 ≤ ‖hertzQ (poincareEdgeParam g s y)‖ := by
  set Λ := sl2c_to_lorentz g.2
  set w : Fin 4 → ℝ := lorentzAction Λ ![s, s, 0, 0] + g.1
  let e2 : Fin 4 → ℝ := lorentzAction Λ ![0, 0, 1, 0]
  let e3 : Fin 4 → ℝ := lorentzAction Λ ![0, 0, 0, 1]
  have hlin : ∀ y : Fin 2 → ℝ,
      poincareEdgeParam g s y = w + (y 0 • e2 + y 1 • e3) := by
    intro y
    unfold poincareEdgeParam lorentzAction
    have hsplit : stdEdgeParam s y = ![s, s, 0, 0] + (y 0 • ![0, 0, 1, 0] + y 1 • ![0, 0, 0, 1]) := by
      ext i; fin_cases i <;> simp [stdEdgeParam]
    rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [w, e2, e3, lorentzAction]
    abel
  have hq_re : ∀ x : Fin 4 → ℝ, (hertzQ x).re = quad (minkowskiMat (d := 4)) x x + 1 := by
    intro x
    rw [hertzQ_re]
    simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  let M : ℝ := 1 + ∑ i : Fin 4, (|e2 i| + |e3 i|)
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : 0 ≤ ∑ i : Fin 4, (|e2 i| + |e3 i|) :=
      Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  let K : ℝ := 2 * (∑ i : Fin 4, |w i|) * M
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    have : 0 ≤ ∑ i : Fin 4, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  let B : ℝ := |quad (minkowskiMat (d := 4)) w w|
  let R : ℝ := 4 * K + 4 * B + 4
  have hR_pos : 0 < R := by dsimp [R, B]; positivity
  refine ⟨min (1 / 16) (1 / (1 + R) ^ 2), lt_min (by norm_num) (by positivity), fun y => ?_⟩
  by_cases hy : R ≤ ‖y‖
  · set v : Fin 4 → ℝ := y 0 • e2 + y 1 • e3
    have hqv : quad (minkowskiMat (d := 4)) v v = y 0 ^ 2 + y 1 ^ 2 := by
      have hv_eq : v = lorentzAction Λ ![0, 0, y 0, y 1] := by
        have : (![0, 0, y 0, y 1] : Fin 4 → ℝ) = y 0 • ![0, 0, 1, 0] + y 1 • ![0, 0, 0, 1] := by
          ext i; fin_cases i <;> simp
        rw [this]; unfold lorentzAction
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
      rw [hv_eq]; unfold lorentzAction
      rw [← quad_congr, lorentz_transpose_mul_minkowskiMat]
      simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hy_le : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
    have hv_comp : ∀ i : Fin 4, |v i| ≤ M * ‖y‖ := fun i => by
      have hy0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
      have hy1 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
      have hle : |e2 i| + |e3 i| ≤ M := by
        have hs := Finset.single_le_sum (f := fun j : Fin 4 => |e2 j| + |e3 j|)
          (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
        dsimp only [M]; linarith
      calc |v i| = |y 0 * e2 i + y 1 * e3 i| := rfl
        _ ≤ |y 0| * |e2 i| + |y 1| * |e3 i| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖y‖ * |e2 i| + ‖y‖ * |e3 i| :=
            add_le_add (mul_le_mul_of_nonneg_right hy0 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hy1 (abs_nonneg _))
        _ = (|e2 i| + |e3 i|) * ‖y‖ := by ring
        _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg y)
    have hq_exp : quad (minkowskiMat (d := 4)) (w + v) (w + v) =
        quad (minkowskiMat (d := 4)) w w + 2 * quad (minkowskiMat (d := 4)) w v +
          quad (minkowskiMat (d := 4)) v v := by
      simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hcross : |2 * quad (minkowskiMat (d := 4)) w v| ≤ K * ‖y‖ := by
      have hq_sum : quad (minkowskiMat (d := 4)) w v =
          ∑ i : Fin 4, minkowskiMat (d := 4) i i * (w i * v i) := by
        simp [quad, minkowskiMat, minkowskiDiag, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hq_sum]
      calc 2 * |∑ i : Fin 4, minkowskiMat (d := 4) i i * (w i * v i)|
          ≤ 2 * ∑ i : Fin 4, |minkowskiMat (d := 4) i i * (w i * v i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ i : Fin 4, (|w i| * (M * ‖y‖)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
            have hη : |minkowskiMat (d := 4) i i| = 1 := by
              fin_cases i <;> simp [minkowskiMat, minkowskiDiag]
            rw [abs_mul, abs_mul, hη, one_mul]
            exact mul_le_mul_of_nonneg_left (hv_comp i) (abs_nonneg _)
        _ = K * ‖y‖ := by rw [← Finset.sum_mul]; dsimp [K]; ring
    have hre_ge : (1 / 4 : ℝ) * ‖y‖ ^ 2 ≤ (hertzQ (poincareEdgeParam g s y)).re := by
      rw [hq_re, hlin y, hq_exp, hqv]
      have hcross_lo := (abs_le.mp hcross).1
      have hB_lo : -B ≤ quad (minkowskiMat (d := 4)) w w := neg_abs_le _
      have hy4 : 4 ≤ ‖y‖ := by dsimp [R, B] at hy; linarith [abs_nonneg (quad (minkowskiMat (d := 4)) w w)]
      have hK_le : K * ‖y‖ ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
        have : 4 * K ≤ ‖y‖ := by dsimp [R, B] at hy; linarith [abs_nonneg (quad (minkowskiMat (d := 4)) w w)]
        nlinarith [norm_nonneg y]
      have hB_le : B ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
        have : 4 * B ≤ ‖y‖ := by dsimp [R, B] at hy; linarith
        nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖y‖]
    have h1y : (1 + ‖y‖) ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
      have : 1 ≤ ‖y‖ := by dsimp [R, B] at hy; linarith [abs_nonneg (quad (minkowskiMat (d := 4)) w w)]
      nlinarith
    have hnorm_ge : (1 / 16 : ℝ) * (1 + ‖y‖) ^ 2 ≤ ‖hertzQ (poincareEdgeParam g s y)‖ := by
      calc (1 / 16 : ℝ) * (1 + ‖y‖) ^ 2 ≤ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by linarith
        _ ≤ (hertzQ (poincareEdgeParam g s y)).re := hre_ge
        _ ≤ ‖hertzQ (poincareEdgeParam g s y)‖ := Complex.re_le_norm _
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hnorm_ge
  · push Not at hy
    have h1 : (1 + ‖y‖) ^ 2 ≤ (1 + R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (1 / (1 + R) ^ 2) * (1 + ‖y‖) ^ 2 ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h2).trans
      (hertzQ_norm_ge_one _)

private def iterPdC : ∀ {n : ℕ}, (Fin n → Fin 4) → ((Fin 4 → ℝ) → ℂ) → ((Fin 4 → ℝ) → ℂ)
  | 0, _, F => F
  | _ + 1, a, F => pdC (a 0) (iterPdC (fun i => a i.succ) F)

private def iterPd : ∀ {n : ℕ}, (Fin n → Fin 4) → ((Fin 4 → ℝ) → ℝ) → ((Fin 4 → ℝ) → ℝ)
  | 0, _, F => F
  | _ + 1, a, F => pd (a 0) (iterPd (fun i => a i.succ) F)

private theorem iterPdC_hertzQ_inv_form (n : ℕ) (a : Fin n → Fin 4) :
    ∃ (d m : ℕ) (P : (Fin 4 → ℝ) → ℂ),
      PolyDeg d P ∧ d + (n + 2) ≤ 2 * (m + 1) ∧
      iterPdC a hertzQInv = hertzQRatio P m := by
  induction n with
  | zero =>
    refine ⟨0, 0, fun _ => 1, ⟨1, rfl⟩, by omega, funext fun x => ?_⟩
    simp [iterPdC, hertzQInv, hertzQRatio]
  | succ n ih =>
    obtain ⟨d, m, P, hP, hdeg, hEq⟩ := ih (fun i => a i.succ)
    have hPd_cd : ContDiff ℝ ∞ P := PolyDeg_contDiff hP
    let P' : (Fin 4 → ℝ) → ℂ := fun x =>
      pdC (a 0) P x * hertzQ x - ((m + 1 : ℕ) : ℂ) * P x * pdC (a 0) hertzQ x
    have hP'_deg : PolyDeg (d + 1) P' := by
      have hterm1 : PolyDeg (d + 1) (fun x => pdC (a 0) P x * hertzQ x) := by
        cases d with
        | zero =>
          rcases hP with ⟨c, rfl⟩
          have h0 : (fun x => pdC (a 0) (fun _ => c) x * hertzQ x) = fun _ => 0 := by
            ext x; simp [pdC_const]
          rw [h0]
          exact PolyDeg_succ ⟨0, rfl⟩
        | succ d' =>
          have := PolyDeg_mul (hP.2.2 (a 0)) PolyDeg_hertzQ
          rwa [show d' + 2 = d' + 1 + 1 by omega] at this
      have hterm2 : PolyDeg (d + 1) (fun x => ((m + 1 : ℕ) : ℂ) * P x * pdC (a 0) hertzQ x) := by
        have h1 := PolyDeg_const_mul ((m + 1 : ℕ) : ℂ) hP
        exact PolyDeg_mul h1 (PolyDeg_pdC_hertzQ (a 0))
      exact PolyDeg_sub hterm1 hterm2
    refine ⟨d + 1, m + 1, P', hP'_deg, by omega, ?_⟩
    change pdC (a 0) (iterPdC (fun i => a i.succ) hertzQInv) = _
    rw [hEq]
    ext x
    have hq_fd : HasFDerivAt hertzQ (fderiv ℝ hertzQ x) x :=
      (hertzQ_contDiff.differentiable (by simp) x).hasFDerivAt
    have hd_num : HasFDerivAt P (fderiv ℝ P x) x := (hPd_cd.differentiable (by simp) x).hasFDerivAt
    have hd_pow : HasFDerivAt (fun y => (hertzQ y) ^ (m + 1))
        ((((m + 1 : ℕ) : ℂ) * (hertzQ x) ^ m) • fderiv ℝ hertzQ x) x :=
      (hasDerivAt_pow (m + 1) (hertzQ x)).comp_hasFDerivAt x hq_fd
    have hd_inv : HasFDerivAt (fun y => ((hertzQ y) ^ (m + 1))⁻¹)
        ((-(((hertzQ x) ^ (m + 1)) ^ 2)⁻¹) •
          ((((m + 1 : ℕ) : ℂ) * (hertzQ x) ^ m) • fderiv ℝ hertzQ x)) x :=
      (hasDerivAt_inv (pow_ne_zero (m + 1) (hertzQ_ne_zero x))).comp_hasFDerivAt x hd_pow
    have hd := hd_num.fun_mul hd_inv
    have hdiv_eq : hertzQRatio P m = fun y => P y * ((hertzQ y) ^ (m + 1))⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    rw [hdiv_eq, pdC, hd.fderiv]
    change P x * (-((hertzQ x ^ (m + 1)) ^ 2)⁻¹ * (((m + 1 : ℕ) : ℂ) * hertzQ x ^ m *
        pdC (a 0) hertzQ x)) + (hertzQ x ^ (m + 1))⁻¹ * pdC (a 0) P x =
      P' x / (hertzQ x) ^ (m + 2)
    have hqne := hertzQ_ne_zero x
    dsimp only [P']
    field_simp [hqne]
    ring

private theorem hertzScalar_iterPd_eq_re (n : ℕ) (a : Fin n → Fin 4) :
    ContDiff ℝ ∞ (iterPdC a hertzQInv) ∧
    iterPd a hertzScalar = fun x => (iterPdC a hertzQInv x).re := by
  induction n with
  | zero =>
    exact ⟨hertzQ_contDiff.inv hertzQ_ne_zero, funext hertzScalar_eq_inv_re⟩
  | succ n ih =>
    obtain ⟨hcd, heq⟩ := ih (fun i => a i.succ)
    refine ⟨pdC_contDiff (a 0) hcd, ?_⟩
    change pd (a 0) (iterPd (fun i => a i.succ) hertzScalar) = _
    rw [heq]
    exact funext fun x => pd_re_eq_pdC_re (a 0) hcd x

private theorem norm_poincareEdgeParam_bound (g : PoincareCover) (s : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y : Fin 2 → ℝ, 1 + ‖poincareEdgeParam g s y‖ ≤ M * (1 + ‖y‖) := by
  let Λ := (sl2c_to_lorentz g.2).val
  let A : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |Λ i j|
  let v0 : Fin 4 → ℝ := Λ *ᵥ ![s, s, 0, 0] + g.1
  have hA_nn : 0 ≤ A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + A + ‖v0‖, by linarith [norm_nonneg v0], fun y => ?_⟩
  have hsplit : poincareEdgeParam g s y = v0 + Λ *ᵥ ![0, 0, y 0, y 1] := by
    unfold poincareEdgeParam lorentzAction
    have hs : stdEdgeParam s y = ![s, s, 0, 0] + ![0, 0, y 0, y 1] := by
      ext i; fin_cases i <;> simp [stdEdgeParam]
    rw [hs, Matrix.mulVec_add]; dsimp only [v0, Λ]; abel
  let v4 : Fin 4 → ℝ := ![0, 0, y 0, y 1]
  have hy4 : ‖v4‖ ≤ ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg y)]
    intro i
    fin_cases i
    · simp [v4, norm_nonneg]
    · simp [v4, norm_nonneg]
    · simpa [v4] using norm_le_pi_norm y 0
    · simpa [v4] using norm_le_pi_norm y 1
  have hΛv4 : ‖Λ *ᵥ v4‖ ≤ A * ‖v4‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hA_nn (norm_nonneg v4))]
    intro i
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin 4, Λ i j * v4 j|
        ≤ ∑ j : Fin 4, |Λ i j * v4 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 4, |Λ i j| * ‖v4‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v4 j) (abs_nonneg _)
      _ = (∑ j : Fin 4, |Λ i j|) * ‖v4‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ A * ‖v4‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun r => ∑ j : Fin 4, |Λ r j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v4)
  have h1 : ‖poincareEdgeParam g s y‖ ≤ ‖v0‖ + A * ‖y‖ := by
    rw [hsplit]
    have htr := norm_add_le v0 (Λ *ᵥ v4)
    have hmul : A * ‖v4‖ ≤ A * ‖y‖ := mul_le_mul_of_nonneg_left hy4 hA_nn
    linarith
  have hb : 0 ≤ ‖v0‖ := norm_nonneg v0
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hprod : 0 ≤ ‖v0‖ * ‖y‖ := mul_nonneg hb hy
  nlinarith

private theorem hertzScalar_iterPd_decay (n : ℕ) (a : Fin n → Fin 4)
    (g : PoincareCover) (s : ℝ) :
    ∃ C : ℝ, ∀ y : Fin 2 → ℝ,
      |iterPd a hertzScalar (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ (n + 2) := by
  obtain ⟨d, m, P, hP, hdeg, hForm⟩ := iterPdC_hertzQ_inv_form n a
  obtain ⟨CP, hCP⟩ := PolyDeg_bound hP
  obtain ⟨c, hc, hQlo⟩ := hertzQ_norm_plane_lower_bound g s
  obtain ⟨M, hM_ge1, hnorm_pe⟩ := norm_poincareEdgeParam_bound g s
  have hM_nn : 0 ≤ M := by linarith
  refine ⟨(max CP 0 * M ^ d) / c ^ (m + 1), fun y => ?_⟩
  rw [(hertzScalar_iterPd_eq_re n a).2, hForm]
  dsimp only [hertzQRatio]
  have h1 : |(P (poincareEdgeParam g s y) / (hertzQ (poincareEdgeParam g s y)) ^ (m + 1)).re| ≤
      ‖P (poincareEdgeParam g s y)‖ / ‖hertzQ (poincareEdgeParam g s y)‖ ^ (m + 1) := by
    calc |(P (poincareEdgeParam g s y) / (hertzQ (poincareEdgeParam g s y)) ^ (m + 1)).re|
        ≤ ‖P (poincareEdgeParam g s y) / (hertzQ (poincareEdgeParam g s y)) ^ (m + 1)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖P (poincareEdgeParam g s y)‖ / ‖hertzQ (poincareEdgeParam g s y)‖ ^ (m + 1) := by
          rw [norm_div, norm_pow]
  have hy1 : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hpe1 : 0 ≤ 1 + ‖poincareEdgeParam g s y‖ := by linarith [norm_nonneg (poincareEdgeParam g s y)]
  have hnum : ‖P (poincareEdgeParam g s y)‖ ≤ (max CP 0 * M ^ d) * (1 + ‖y‖) ^ d := by
    calc ‖P (poincareEdgeParam g s y)‖
        ≤ CP * (1 + ‖poincareEdgeParam g s y‖) ^ d := hCP _
      _ ≤ max CP 0 * (1 + ‖poincareEdgeParam g s y‖) ^ d :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hpe1 d)
      _ ≤ max CP 0 * (M * (1 + ‖y‖)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpe1 (hnorm_pe y) d) (le_max_right _ _)
      _ = (max CP 0 * M ^ d) * (1 + ‖y‖) ^ d := by rw [mul_pow]; ring
  have hden : c ^ (m + 1) * (1 + ‖y‖) ^ (2 * (m + 1)) ≤
      ‖hertzQ (poincareEdgeParam g s y)‖ ^ (m + 1) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg hc.le (pow_nonneg hy1.le 2)) (hQlo y) (m + 1)
    rw [mul_pow, ← pow_mul] at hpow
    simpa only [mul_comm 2 (m + 1)] using hpow
  have hcm_pos : 0 < c ^ (m + 1) := pow_pos hc (m + 1)
  have hpos_d : 0 < c ^ (m + 1) * (1 + ‖y‖) ^ (2 * (m + 1)) :=
    mul_pos hcm_pos (pow_pos hy1 (2 * (m + 1)))
  have hpos_r : 0 < c ^ (m + 1) * (1 + ‖y‖) ^ (n + 2) :=
    mul_pos hcm_pos (pow_pos hy1 (n + 2))
  have hmaxM_nn : 0 ≤ max CP 0 * M ^ d := mul_nonneg (le_max_right _ _) (pow_nonneg hM_nn d)
  have hle_pow : (1 + ‖y‖) ^ d * (1 + ‖y‖) ^ (n + 2) ≤ (1 + ‖y‖) ^ (2 * (m + 1)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith [norm_nonneg y]) hdeg
  have hquot : ‖P (poincareEdgeParam g s y)‖ / ‖hertzQ (poincareEdgeParam g s y)‖ ^ (m + 1) ≤
      ((max CP 0 * M ^ d) / c ^ (m + 1)) / (1 + ‖y‖) ^ (n + 2) := by
    calc ‖P (poincareEdgeParam g s y)‖ / ‖hertzQ (poincareEdgeParam g s y)‖ ^ (m + 1)
        ≤ ((max CP 0 * M ^ d) * (1 + ‖y‖) ^ d) / (c ^ (m + 1) * (1 + ‖y‖) ^ (2 * (m + 1))) :=
          div_le_div₀ (mul_nonneg hmaxM_nn (pow_nonneg hy1.le d)) hnum hpos_d hden
      _ ≤ ((max CP 0 * M ^ d) / c ^ (m + 1)) / (1 + ‖y‖) ^ (n + 2) := by
          rw [div_div, div_le_div_iff₀ hpos_d hpos_r]
          calc (max CP 0 * M ^ d) * (1 + ‖y‖) ^ d * (c ^ (m + 1) * (1 + ‖y‖) ^ (n + 2))
              = (max CP 0 * M ^ d) * c ^ (m + 1) * ((1 + ‖y‖) ^ d * (1 + ‖y‖) ^ (n + 2)) := by ring
            _ ≤ (max CP 0 * M ^ d) * c ^ (m + 1) * (1 + ‖y‖) ^ (2 * (m + 1)) :=
                mul_le_mul_of_nonneg_left hle_pow (mul_nonneg hmaxM_nn hcm_pos.le)
            _ = (max CP 0 * M ^ d) * (c ^ (m + 1) * (1 + ‖y‖) ^ (2 * (m + 1))) := by ring
  exact h1.trans hquot

private theorem pd_eq_deriv_along {F : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (a : Fin 4) {v : ℝ}
    (hF : DifferentiableAt ℝ F x)
    (hd : HasDerivAt (fun t : ℝ => F (x + t • (Pi.single a 1 : Fin 4 → ℝ))) v 0) :
    pd a F x = v := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • (Pi.single a 1 : Fin 4 → ℝ)) (Pi.single a 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • (Pi.single a 1 : Fin 4 → ℝ)) := by
    simpa using hF.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => F (x + t • (Pi.single a 1 : Fin 4 → ℝ))) (pd a F x) 0 :=
    hF0.comp_hasDerivAt 0 hγ
  exact hcomp.unique hd

private theorem pd_eq_of_eq_on_t0 {F G : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hFG : ∀ y : Fin 4 → ℝ, y 0 = 0 → F y = G y)
    {a : Fin 4} (ha : a ≠ 0) (hx0 : x 0 = 0) :
    pd a F x = pd a G x := by
  have hγ : HasDerivAt (fun t : ℝ => x + t • (Pi.single a 1 : Fin 4 → ℝ)) (Pi.single a 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Fin 4 → ℝ))
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • (Pi.single a 1 : Fin 4 → ℝ)) := by
    simpa using hF.hasFDerivAt
  have hG0 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • (Pi.single a 1 : Fin 4 → ℝ)) := by
    simpa using hG.hasFDerivAt
  have hdF : HasDerivAt (fun t : ℝ => F (x + t • (Pi.single a 1 : Fin 4 → ℝ))) (pd a F x) 0 :=
    hF0.comp_hasDerivAt 0 hγ
  have hdG : HasDerivAt (fun t : ℝ => G (x + t • (Pi.single a 1 : Fin 4 → ℝ))) (pd a G x) 0 :=
    hG0.comp_hasDerivAt 0 hγ
  have heq : (fun t : ℝ => F (x + t • (Pi.single a 1 : Fin 4 → ℝ))) =
      fun t => G (x + t • (Pi.single a 1 : Fin 4 → ℝ)) := by
    funext t
    refine hFG _ ?_
    simp [hx0, Pi.single_eq_of_ne ha.symm]
  rw [heq] at hdF
  exact hdF.unique hdG

private theorem flatDalembertian_pd {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (c : Fin 4) (x : Fin 4 → ℝ) :
    flatDalembertian (pd c f) x = pd c (flatDalembertian f) x := by
  unfold flatDalembertian
  have hdiff : ∀ a : Fin 4, DifferentiableAt ℝ
      (fun y => minkowskiMat (d := 4) a a * pd a (pd a f) y) x := fun a =>
    (differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn a) a) (mem_univ x)).const_mul _
  rw [pd_sum Finset.univ (fun a _ => hdiff a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
    (smooth_pd isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn a) a) (mem_univ x))]
  congr 1
  have h1 : pd a (pd c f) = pd c (pd a f) :=
    funext fun y => pd_comm isOpen_univ hf.contDiffOn (mem_univ y) a c
  rw [h1, pd_comm isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn a) (mem_univ x) a c]

private theorem localizedGW_smooth_symm_tr_lor_ein :
    Smooth Set.univ localizedGW ∧
    (∀ x, (localizedGW x)ᵀ = localizedGW x) ∧
    (∀ x, metricTraceFlat localizedGW x = 0) ∧
    (∀ x μ, lorenzDiv localizedGW μ x = 0) ∧
    (∀ b d x, linRicci localizedGW b d x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x = 0) := by
  obtain ⟨hΦ_cd, hΦ_wave⟩ := hertzScalar_smooth_and_wave_aux
  have hpd1_cd : ∀ a, ContDiff ℝ ∞ (pd a hertzScalar) := fun a =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hΦ_cd.contDiffOn a)
  have hpd2_cd : ∀ a b, ContDiff ℝ ∞ (pd a (pd b hertzScalar)) := fun a b =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd1_cd b).contDiffOn a)
  have hpd3_cd : ∀ a b c, ContDiff ℝ ∞ (pd a (pd b (pd c hertzScalar))) := fun a b c =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd2_cd b c).contDiffOn a)
  have hsmooth : Smooth Set.univ localizedGW := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [localizedGW, Matrix.of_apply, Fin.isValue]
    all_goals
      first
      | exact contDiffOn_const
      | exact (contDiff_const.mul (hpd3_cd _ _ _)).contDiffOn
      | exact (contDiff_const.mul (hpd3_cd _ _ _)).neg.contDiffOn
      | exact ((hpd3_cd _ _ _).sub (hpd3_cd _ _ _)).contDiffOn
      | exact ((hpd3_cd _ _ _).add (hpd3_cd _ _ _)).neg.contDiffOn
      | exact ((hpd3_cd _ _ _).add (hpd3_cd _ _ _)).contDiffOn
  have hsymm : ∀ x, (localizedGW x)ᵀ = localizedGW x := fun x => by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [localizedGW]
  have htr : ∀ x, metricTraceFlat localizedGW x = 0 := fun x => by
    rw [metricTraceFlat_eq_diag]
    simp [Fin.sum_univ_four, localizedGW, minkowskiMat, minkowskiDiag]
  have hcomm1 : ∀ (a b : Fin 4) {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      pd a (pd b f) = pd b (pd a f) := fun a b _ hf =>
    funext fun y => pd_comm isOpen_univ hf.contDiffOn (mem_univ y) a b
  have hlor : ∀ x μ, lorenzDiv localizedGW μ x = 0 := by
    intro x μ
    rw [lorenzDiv_eq_h_sub_trace isOpen_univ hsmooth (mem_univ x) μ]
    have htr0 : pd μ (metricTraceFlat localizedGW) x = 0 := by
      have : metricTraceFlat localizedGW = fun _ => 0 := funext htr
      rw [this, pd_const]
    rw [htr0, mul_zero, sub_zero]
    simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag]
    have hμ_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    rcases hμ_cases with rfl | rfl | rfl | rfl
    · have h0 : ∀ a : Fin 4, (fun y => localizedGW y a 0) = fun _ => 0 := fun a => by
        ext y; fin_cases a <;> simp [localizedGW]
      simp [h0, pd_const]
    · have f0 : (fun y => localizedGW y 0 1) = fun _ => 0 := by ext y; simp [localizedGW]
      have f1 : (fun y => localizedGW y 1 1) = fun y => 2 * pd 1 (pd 2 (pd 3 hertzScalar)) y := by
        ext y; simp [localizedGW]
      have f2 : (fun y => localizedGW y 2 1) =
          fun y => pd 2 (pd 2 (pd 3 hertzScalar)) y - pd 1 (pd 1 (pd 3 hertzScalar)) y := by
        ext y; simp [localizedGW]
      have f3 : (fun y => localizedGW y 3 1) =
          fun y => -(pd 2 (pd 1 (pd 1 hertzScalar)) y + pd 2 (pd 2 (pd 2 hertzScalar)) y) := by
        ext y; simp [localizedGW]
      rw [f0, f1, f2, f3, pd_const,
        pd_const_mul 2 ((hpd3_cd 1 2 3).differentiable (by simp) x),
        pd_sub ((hpd3_cd 2 2 3).differentiable (by simp) x)
          ((hpd3_cd 1 1 3).differentiable (by simp) x),
        pd_neg (((hpd3_cd 2 1 1).add (hpd3_cd 2 2 2)).differentiable (by simp) x),
        pd_add ((hpd3_cd 2 1 1).differentiable (by simp) x)
          ((hpd3_cd 2 2 2).differentiable (by simp) x)]
      have e1 : pd 2 (pd 1 (pd 1 (pd 3 hertzScalar))) x =
          pd 1 (pd 1 (pd 2 (pd 3 hertzScalar))) x := by
        rw [hcomm1 2 1 (hpd2_cd 1 3), hcomm1 2 1 (hpd1_cd 3)]
      have e2 : pd 3 (pd 2 (pd 1 (pd 1 hertzScalar))) x =
          pd 1 (pd 1 (pd 2 (pd 3 hertzScalar))) x := by
        rw [hcomm1 3 2 (hpd2_cd 1 1), hcomm1 3 1 (hpd1_cd 1), hcomm1 3 1 hΦ_cd]
        rw [hcomm1 2 1 (hpd2_cd 1 3), hcomm1 2 1 (hpd1_cd 3)]
      have e3 : pd 3 (pd 2 (pd 2 (pd 2 hertzScalar))) x =
          pd 2 (pd 2 (pd 2 (pd 3 hertzScalar))) x := by
        rw [hcomm1 3 2 (hpd2_cd 2 2), hcomm1 3 2 (hpd1_cd 2), hcomm1 3 2 hΦ_cd]
      rw [e1, e2, e3]; norm_num; ring
    · have f0 : (fun y => localizedGW y 0 2) = fun _ => 0 := by ext y; simp [localizedGW]
      have f1 : (fun y => localizedGW y 1 2) =
          fun y => pd 2 (pd 2 (pd 3 hertzScalar)) y - pd 1 (pd 1 (pd 3 hertzScalar)) y := by
        ext y; simp [localizedGW]
      have f2 : (fun y => localizedGW y 2 2) =
          fun y => -(2 * pd 1 (pd 2 (pd 3 hertzScalar)) y) := by
        ext y; simp [localizedGW]
      have f3 : (fun y => localizedGW y 3 2) =
          fun y => pd 1 (pd 1 (pd 1 hertzScalar)) y + pd 1 (pd 2 (pd 2 hertzScalar)) y := by
        ext y; simp [localizedGW]
      rw [f0, f1, f2, f3, pd_const,
        pd_sub ((hpd3_cd 2 2 3).differentiable (by simp) x)
          ((hpd3_cd 1 1 3).differentiable (by simp) x),
        pd_neg (((hpd3_cd 1 2 3).differentiable (by simp) x).const_mul 2),
        pd_const_mul 2 ((hpd3_cd 1 2 3).differentiable (by simp) x),
        pd_add ((hpd3_cd 1 1 1).differentiable (by simp) x)
          ((hpd3_cd 1 2 2).differentiable (by simp) x)]
      have e1 : pd 2 (pd 1 (pd 2 (pd 3 hertzScalar))) x =
          pd 1 (pd 2 (pd 2 (pd 3 hertzScalar))) x := by
        rw [hcomm1 2 1 (hpd2_cd 2 3)]
      have e2 : pd 3 (pd 1 (pd 1 (pd 1 hertzScalar))) x =
          pd 1 (pd 1 (pd 1 (pd 3 hertzScalar))) x := by
        rw [hcomm1 3 1 (hpd2_cd 1 1), hcomm1 3 1 (hpd1_cd 1), hcomm1 3 1 hΦ_cd]
      have e3 : pd 3 (pd 1 (pd 2 (pd 2 hertzScalar))) x =
          pd 1 (pd 2 (pd 2 (pd 3 hertzScalar))) x := by
        rw [hcomm1 3 1 (hpd2_cd 2 2), hcomm1 3 2 (hpd1_cd 2), hcomm1 3 2 hΦ_cd]
      rw [e1, e2, e3]; norm_num; ring
    · have f0 : (fun y => localizedGW y 0 3) = fun _ => 0 := by ext y; simp [localizedGW]
      have f1 : (fun y => localizedGW y 1 3) =
          fun y => -(pd 2 (pd 1 (pd 1 hertzScalar)) y + pd 2 (pd 2 (pd 2 hertzScalar)) y) := by
        ext y; simp [localizedGW]
      have f2 : (fun y => localizedGW y 2 3) =
          fun y => pd 1 (pd 1 (pd 1 hertzScalar)) y + pd 1 (pd 2 (pd 2 hertzScalar)) y := by
        ext y; simp [localizedGW]
      have f3 : (fun y => localizedGW y 3 3) = fun _ => 0 := by ext y; simp [localizedGW]
      rw [f0, f1, f2, f3, pd_const, pd_const,
        pd_neg (((hpd3_cd 2 1 1).add (hpd3_cd 2 2 2)).differentiable (by simp) x),
        pd_add ((hpd3_cd 2 1 1).differentiable (by simp) x)
          ((hpd3_cd 2 2 2).differentiable (by simp) x),
        pd_add ((hpd3_cd 1 1 1).differentiable (by simp) x)
          ((hpd3_cd 1 2 2).differentiable (by simp) x)]
      have e1 : pd 1 (pd 2 (pd 1 (pd 1 hertzScalar))) x =
          pd 2 (pd 1 (pd 1 (pd 1 hertzScalar))) x := by
        rw [hcomm1 1 2 (hpd2_cd 1 1)]
      have e2 : pd 1 (pd 2 (pd 2 (pd 2 hertzScalar))) x =
          pd 2 (pd 1 (pd 2 (pd 2 hertzScalar))) x := by
        rw [hcomm1 1 2 (hpd2_cd 2 2)]
      rw [e1, e2]; norm_num
  have hbox_pd3 : ∀ a b c x, flatDalembertian (pd a (pd b (pd c hertzScalar))) x = 0 := by
    intro a b c x
    have h1 : flatDalembertian (pd c hertzScalar) = fun _ => 0 := by
      ext y; rw [flatDalembertian_pd hΦ_cd c y, show flatDalembertian hertzScalar = fun _ => 0 from
        funext hΦ_wave, pd_const]
    have h2 : flatDalembertian (pd b (pd c hertzScalar)) = fun _ => 0 := by
      ext y; rw [flatDalembertian_pd (hpd1_cd c) b y, h1, pd_const]
    rw [flatDalembertian_pd (hpd2_cd b c) a x, h2, pd_const]
  have hbox_gw : ∀ a b x, flatDalembertian (fun y => localizedGW y a b) x = 0 := by
    intro a b x
    have hbox_add : ∀ {f g : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        flatDalembertian (fun y => f y + g y) x = flatDalembertian f x + flatDalembertian g x := by
      intro f g hf hg
      unfold flatDalembertian
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : pd e (fun y => f y + g y) = fun y => pd e f y + pd e g y :=
        funext fun y => pd_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) e
      rw [h1, pd_add (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn e)
        (mem_univ x)) (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hg.contDiffOn e)
        (mem_univ x))]; ring
    have hbox_sub : ∀ {f g : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        flatDalembertian (fun y => f y - g y) x = flatDalembertian f x - flatDalembertian g x := by
      intro f g hf hg
      unfold flatDalembertian
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : pd e (fun y => f y - g y) = fun y => pd e f y - pd e g y :=
        funext fun y => pd_sub (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) e
      rw [h1, pd_sub (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn e)
        (mem_univ x)) (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hg.contDiffOn e)
        (mem_univ x))]; ring
    have hbox_neg : ∀ {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f →
        flatDalembertian (fun y => -f y) x = -flatDalembertian f x := by
      intro f hf
      unfold flatDalembertian
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : pd e (fun y => -f y) = fun y => -pd e f y :=
        funext fun y => pd_neg (hf.differentiable (by simp) y) e
      rw [h1, pd_neg (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hf.contDiffOn e)
        (mem_univ x))]; ring
    have hbox_cmul : ∀ (r : ℝ) {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f →
        flatDalembertian (fun y => r * f y) x = r * flatDalembertian f x := by
      intro r f hf
      unfold flatDalembertian
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : pd e (fun y => r * f y) = fun y => r * pd e f y :=
        funext fun y => pd_const_mul r (hf.differentiable (by simp) y) e
      rw [h1, pd_const_mul r (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ hf.contDiffOn e) (mem_univ x))]; ring
    have hbox_zero : flatDalembertian (fun _ : Fin 4 → ℝ => (0 : ℝ)) x = 0 := by
      unfold flatDalembertian
      refine Finset.sum_eq_zero fun e _ => ?_
      have : pd e (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 e
      rw [this, pd_const, mul_zero]
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
    rcases ha_cases with rfl | rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl | rfl
    all_goals
      simp only [localizedGW, Matrix.of_apply, and_self, and_false, false_and, or_false,
        false_or, or_self, ↓reduceIte, Fin.reduceEq]
      first
      | exact hbox_zero
      | (rw [hbox_cmul 2 (hpd3_cd _ _ _), hbox_pd3]; ring)
      | (rw [hbox_neg (contDiff_const.mul (hpd3_cd _ _ _)), hbox_cmul 2 (hpd3_cd _ _ _), hbox_pd3]; ring)
      | (rw [hbox_sub (hpd3_cd _ _ _) (hpd3_cd _ _ _), hbox_pd3, hbox_pd3]; ring)
      | (rw [hbox_neg ((hpd3_cd _ _ _).add (hpd3_cd _ _ _)), hbox_add (hpd3_cd _ _ _) (hpd3_cd _ _ _),
          hbox_pd3, hbox_pd3]; ring)
      | (rw [hbox_add (hpd3_cd _ _ _) (hpd3_cd _ _ _), hbox_pd3, hbox_pd3]; ring)
  have hric0 : ∀ b d x, linRicci localizedGW b d x = 0 := by
    intro b d x
    rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hsmooth (fun y _ => hsymm y) (mem_univ x) b d,
      hbox_gw b d x]
    have hl1 : lorenzDiv localizedGW d = fun _ => 0 := funext fun y => hlor y d
    have hl2 : lorenzDiv localizedGW b = fun _ => 0 := funext fun y => hlor y b
    rw [hl1, hl2, pd_const, pd_const]
    ring
  have hein0 : ∀ x, linEinsteinMatrix localizedGW x = 0 := fun x => by
    ext b d
    simp [linEinsteinMatrix, linEinstein, linScalarCurvature, hric0]
  exact ⟨hsmooth, hsymm, htr, hlor, hric0, hein0⟩

private theorem localizedGW_admissible : AdmissiblePerturbation localizedGW := by
  obtain ⟨hsmooth, hsymm, -, -, hric0, -⟩ := localizedGW_smooth_symm_tr_lor_ein
  obtain ⟨hΦ_cd, -⟩ := hertzScalar_smooth_and_wave_aux
  have hpd1_cd : ∀ a, ContDiff ℝ ∞ (pd a hertzScalar) := fun a =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hΦ_cd.contDiffOn a)
  have hpd2_cd : ∀ a b, ContDiff ℝ ∞ (pd a (pd b hertzScalar)) := fun a b =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd1_cd b).contDiffOn a)
  have hpd3_cd : ∀ a b c, ContDiff ℝ ∞ (pd a (pd b (pd c hertzScalar))) := fun a b c =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd2_cd b c).contDiffOn a)
  have hpd4_cd : ∀ a b c d, ContDiff ℝ ∞ (pd a (pd b (pd c (pd d hertzScalar)))) := fun a b c d =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd3_cd b c d).contDiffOn a)
  refine ⟨hsmooth, hsymm, fun g s => ?_, fun g => ?_⟩
  · obtain ⟨B, hBnn, h4_bd, h5_bd⟩ : ∃ B : ℝ, 0 ≤ B ∧
        (∀ (i j k l : Fin 4) (y : Fin 2 → ℝ),
          |pd i (pd j (pd k (pd l hertzScalar))) (poincareEdgeParam g s y)| ≤ B / (1 + ‖y‖) ^ 2) ∧
        (∀ (i j k l r : Fin 4) (y : Fin 2 → ℝ),
          |pd i (pd j (pd k (pd l (pd r hertzScalar)))) (poincareEdgeParam g s y)| ≤
            B / (1 + ‖y‖) ^ 3) := by
      have h4 : ∀ (α : Fin 4 → Fin 4), ∃ C : ℝ, ∀ y : Fin 2 → ℝ,
          |iterPd α hertzScalar (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 := fun α => by
        obtain ⟨C, hC⟩ := hertzScalar_iterPd_decay 4 α g s
        refine ⟨max C 0, fun y => (hC y).trans ?_⟩
        have h1 : C / (1 + ‖y‖) ^ (4 + 2) ≤ max C 0 / (1 + ‖y‖) ^ (4 + 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        have hpow : (1 + ‖y‖) ^ 2 ≤ (1 + ‖y‖) ^ (4 + 2) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega)
        exact h1.trans (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hpow)
      have h5 : ∀ (α : Fin 5 → Fin 4), ∃ C : ℝ, ∀ y : Fin 2 → ℝ,
          |iterPd α hertzScalar (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3 := fun α => by
        obtain ⟨C, hC⟩ := hertzScalar_iterPd_decay 5 α g s
        refine ⟨max C 0, fun y => (hC y).trans ?_⟩
        have h1 : C / (1 + ‖y‖) ^ (5 + 2) ≤ max C 0 / (1 + ‖y‖) ^ (5 + 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        have hpow : (1 + ‖y‖) ^ 3 ≤ (1 + ‖y‖) ^ (5 + 2) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg y]) (by omega)
        exact h1.trans (div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hpow)
      choose C4 hC4 using h4
      choose C5 hC5 using h5
      let B0 : ℝ := (∑ α : Fin 4 → Fin 4, max (C4 α) 0) + (∑ α : Fin 5 → Fin 4, max (C5 α) 0)
      refine ⟨B0, add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
          (Finset.sum_nonneg fun _ _ => le_max_right _ _), fun i j k l y => ?_,
          fun i j k l r y => ?_⟩
      · have hle : C4 ![i, j, k, l] ≤ B0 := by
          have h1 : max (C4 ![i, j, k, l]) 0 ≤ ∑ β : Fin 4 → Fin 4, max (C4 β) 0 :=
            Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
          have h2 : 0 ≤ ∑ β : Fin 5 → Fin 4, max (C5 β) 0 :=
            Finset.sum_nonneg fun _ _ => le_max_right _ _
          dsimp [B0]; linarith [le_max_left (C4 ![i, j, k, l]) 0]
        exact (hC4 ![i, j, k, l] y).trans (div_le_div_of_nonneg_right hle (by positivity))
      · have hle : C5 ![i, j, k, l, r] ≤ B0 := by
          have h1 : max (C5 ![i, j, k, l, r]) 0 ≤ ∑ β : Fin 5 → Fin 4, max (C5 β) 0 :=
            Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ _)
          have h2 : 0 ≤ ∑ β : Fin 4 → Fin 4, max (C4 β) 0 :=
            Finset.sum_nonneg fun _ _ => le_max_right _ _
          dsimp [B0]; linarith [le_max_left (C5 ![i, j, k, l, r]) 0]
        exact (hC5 ![i, j, k, l, r] y).trans (div_le_div_of_nonneg_right hle (by positivity))
    refine ⟨2 * B, fun y a b c d => ?_⟩
    have h2B2 : 2 * B / (1 + ‖y‖) ^ 2 = 2 * (B / (1 + ‖y‖) ^ 2) := by ring
    have h2B3 : 2 * B / (1 + ‖y‖) ^ 3 = 2 * (B / (1 + ‖y‖) ^ 3) := by ring
    have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
    have h1_zero : |pd c (fun _ : Fin 4 → ℝ => (0 : ℝ)) (poincareEdgeParam g s y)| ≤
        2 * B / (1 + ‖y‖) ^ 2 := by rw [pd_const, abs_zero]; positivity
    have h1_cmul2 : ∀ i j k : Fin 4,
        |pd c (fun z => 2 * pd i (pd j (pd k hertzScalar)) z) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 2 := fun i j k => by
      rw [pd_const_mul 2 ((hpd3_cd i j k).differentiable (by simp) _), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), h2B2]
      linarith [h4_bd c i j k y]
    have h1_ncmul2 : ∀ i j k : Fin 4,
        |pd c (fun z => -(2 * pd i (pd j (pd k hertzScalar)) z)) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 2 := fun i j k => by
      rw [pd_neg (((hpd3_cd i j k).differentiable (by simp) _).const_mul 2),
        pd_const_mul 2 ((hpd3_cd i j k).differentiable (by simp) _), abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), h2B2]
      linarith [h4_bd c i j k y]
    have h1_sub : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (fun z => pd i₁ (pd j₁ (pd k₁ hertzScalar)) z -
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 2 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      rw [pd_sub ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) _)
        ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) _), h2B2, abs_le]
      have b1 := h4_bd c i₁ j₁ k₁ y; have b2 := h4_bd c i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    have h1_nadd : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (fun z => -(pd i₁ (pd j₁ (pd k₁ hertzScalar)) z +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z)) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 2 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      rw [pd_neg (((hpd3_cd i₁ j₁ k₁).add (hpd3_cd i₂ j₂ k₂)).differentiable (by simp) _),
        pd_add ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) _)
          ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) _), abs_neg, h2B2, abs_le]
      have b1 := h4_bd c i₁ j₁ k₁ y; have b2 := h4_bd c i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    have h1_add : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (fun z => pd i₁ (pd j₁ (pd k₁ hertzScalar)) z +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 2 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      rw [pd_add ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) _)
        ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) _), h2B2, abs_le]
      have b1 := h4_bd c i₁ j₁ k₁ y; have b2 := h4_bd c i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    have h2_zero : |pd c (pd d (fun _ : Fin 4 → ℝ => (0 : ℝ))) (poincareEdgeParam g s y)| ≤
        2 * B / (1 + ‖y‖) ^ 3 := by
      have hz : pd d (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 d
      rw [hz, pd_const, abs_zero]; positivity
    have h2_cmul2 : ∀ i j k : Fin 4,
        |pd c (pd d (fun z => 2 * pd i (pd j (pd k hertzScalar)) z)) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 3 := fun i j k => by
      have h1 : pd d (fun x => 2 * pd i (pd j (pd k hertzScalar)) x) =
          fun x => 2 * pd d (pd i (pd j (pd k hertzScalar))) x :=
        funext fun x => pd_const_mul 2 ((hpd3_cd i j k).differentiable (by simp) x) d
      rw [h1, pd_const_mul 2 ((hpd4_cd d i j k).differentiable (by simp) _), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), h2B3]
      linarith [h5_bd c d i j k y]
    have h2_ncmul2 : ∀ i j k : Fin 4,
        |pd c (pd d (fun z => -(2 * pd i (pd j (pd k hertzScalar)) z))) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 3 := fun i j k => by
      have h1 : pd d (fun x => -(2 * pd i (pd j (pd k hertzScalar)) x)) =
          fun x => -(2 * pd d (pd i (pd j (pd k hertzScalar))) x) := funext fun x => by
        rw [pd_neg (((hpd3_cd i j k).differentiable (by simp) x).const_mul 2),
          pd_const_mul 2 ((hpd3_cd i j k).differentiable (by simp) x)]
      rw [h1, pd_neg (((hpd4_cd d i j k).differentiable (by simp) _).const_mul 2),
        pd_const_mul 2 ((hpd4_cd d i j k).differentiable (by simp) _), abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), h2B3]
      linarith [h5_bd c d i j k y]
    have h2_sub : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (pd d (fun z => pd i₁ (pd j₁ (pd k₁ hertzScalar)) z -
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z)) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 3 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      have h1 : pd d (fun x => pd i₁ (pd j₁ (pd k₁ hertzScalar)) x -
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) x) = fun x =>
          pd d (pd i₁ (pd j₁ (pd k₁ hertzScalar))) x - pd d (pd i₂ (pd j₂ (pd k₂ hertzScalar))) x :=
        funext fun x => pd_sub ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) x)
          ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) x) d
      rw [h1, pd_sub ((hpd4_cd d i₁ j₁ k₁).differentiable (by simp) _)
        ((hpd4_cd d i₂ j₂ k₂).differentiable (by simp) _), h2B3, abs_le]
      have b1 := h5_bd c d i₁ j₁ k₁ y; have b2 := h5_bd c d i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    have h2_nadd : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (pd d (fun z => -(pd i₁ (pd j₁ (pd k₁ hertzScalar)) z +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z))) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 3 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      have h1 : pd d (fun x => -(pd i₁ (pd j₁ (pd k₁ hertzScalar)) x +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) x)) = fun x =>
          -(pd d (pd i₁ (pd j₁ (pd k₁ hertzScalar))) x +
            pd d (pd i₂ (pd j₂ (pd k₂ hertzScalar))) x) := funext fun x => by
        rw [pd_neg (((hpd3_cd i₁ j₁ k₁).add (hpd3_cd i₂ j₂ k₂)).differentiable (by simp) x),
          pd_add ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) x)
            ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) x)]
      rw [h1, pd_neg (((hpd4_cd d i₁ j₁ k₁).add (hpd4_cd d i₂ j₂ k₂)).differentiable (by simp) _),
        pd_add ((hpd4_cd d i₁ j₁ k₁).differentiable (by simp) _)
          ((hpd4_cd d i₂ j₂ k₂).differentiable (by simp) _), abs_neg, h2B3, abs_le]
      have b1 := h5_bd c d i₁ j₁ k₁ y; have b2 := h5_bd c d i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    have h2_add : ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 4,
        |pd c (pd d (fun z => pd i₁ (pd j₁ (pd k₁ hertzScalar)) z +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) z)) (poincareEdgeParam g s y)| ≤
          2 * B / (1 + ‖y‖) ^ 3 := fun i₁ j₁ k₁ i₂ j₂ k₂ => by
      have h1 : pd d (fun x => pd i₁ (pd j₁ (pd k₁ hertzScalar)) x +
          pd i₂ (pd j₂ (pd k₂ hertzScalar)) x) = fun x =>
          pd d (pd i₁ (pd j₁ (pd k₁ hertzScalar))) x +
            pd d (pd i₂ (pd j₂ (pd k₂ hertzScalar))) x := funext fun x =>
        pd_add ((hpd3_cd i₁ j₁ k₁).differentiable (by simp) x)
          ((hpd3_cd i₂ j₂ k₂).differentiable (by simp) x) d
      rw [h1, pd_add ((hpd4_cd d i₁ j₁ k₁).differentiable (by simp) _)
        ((hpd4_cd d i₂ j₂ k₂).differentiable (by simp) _), h2B3, abs_le]
      have b1 := h5_bd c d i₁ j₁ k₁ y; have b2 := h5_bd c d i₂ j₂ k₂ y
      rw [abs_le] at b1 b2; constructor <;> linarith
    rcases ha_cases with rfl | rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl | rfl
    · simp only [localizedGW, Matrix.of_apply, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_false, false_and, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_false, false_and, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_false, false_and, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, ↓reduceIte]
      exact ⟨h1_cmul2 1 2 3, h2_cmul2 1 2 3⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_sub 2 2 3 1 1 3, h2_sub 2 2 3 1 1 3⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_nadd 2 1 1 2 2 2, h2_nadd 2 1 1 2 2 2⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, false_and, false_or, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_sub 2 2 3 1 1 3, h2_sub 2 2 3 1 1 3⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_ncmul2 1 2 3, h2_ncmul2 1 2 3⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, false_and, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_add 1 1 1 1 2 2, h2_add 1 1 1 1 2 2⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, false_and, or_false, false_or, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_nadd 2 1 1 2 2 2, h2_nadd 2 1 1 2 2 2⟩
    · simp only [localizedGW, Matrix.of_apply, and_self, and_false, false_and, or_false, false_or, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_add 1 1 1 1 2 2, h2_add 1 1 1 1 2 2⟩
    · simp only [localizedGW, Matrix.of_apply, and_false, false_and, or_false, ↓reduceIte, Fin.reduceEq]
      exact ⟨h1_zero, h2_zero⟩
  · have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix localizedGW (poincareEdgeParam g z.1 z.2))
          (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
      funext z
      have h0 : linRicciMatrix localizedGW (poincareEdgeParam g z.1 z.2) = 0 := by
        ext a b; exact hric0 a b _
      simp [h0, quad]
    rw [heq]
    exact integrable_zero _ _ _

private theorem localizedGW_riemann_val :
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] = 448 / 243 := by
  obtain ⟨hsmooth, hsymm, -, -, -, -⟩ := localizedGW_smooth_symm_tr_lor_ein
  obtain ⟨hΦ_cd, hΦ_wave⟩ := hertzScalar_smooth_and_wave_aux
  have hpd1_cd : ∀ a, ContDiff ℝ ∞ (pd a hertzScalar) := fun a =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ hΦ_cd.contDiffOn a)
  have hpd2_cd : ∀ a b, ContDiff ℝ ∞ (pd a (pd b hertzScalar)) := fun a b =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd1_cd b).contDiffOn a)
  have hpd3_cd : ∀ a b c, ContDiff ℝ ∞ (pd a (pd b (pd c hertzScalar))) := fun a b c =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd2_cd b c).contDiffOn a)
  have hpd4_cd : ∀ a b c d, ContDiff ℝ ∞ (pd a (pd b (pd c (pd d hertzScalar)))) := fun a b c d =>
    contDiffOn_univ.mp (smooth_pd isOpen_univ (hpd3_cd b c d).contDiffOn a)
  have hcomm1 : ∀ (a b : Fin 4) {f : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      pd a (pd b f) = pd b (pd a f) := fun a b _ hf =>
    funext fun y => pd_comm isOpen_univ hf.contDiffOn (mem_univ y) a b
  have hriem_val : linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] = 448 / 243 := by
    have hspatial : ∀ y : Fin 4 → ℝ, ∀ μ : Fin 4, localizedGW y 0 μ = 0 := fun y μ => by
      fin_cases μ <;> simp [localizedGW]
    have hspatial' : ∀ y : Fin 4 → ℝ, ∀ μ : Fin 4, localizedGW y μ 0 = 0 := fun y μ => by
      fin_cases μ <;> simp [localizedGW]
    have hlin_eq : linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] =
        -(1 / 2 : ℝ) * pd 0 (pd 0 (fun y => localizedGW y 1 2)) ![0, 1, 0, 1] := by
      have hz0 : ∀ a b μ, pd a (pd b (fun y => localizedGW y 0 μ)) ![0, 1, 0, 1] = 0 :=
        fun a b μ => by
          have : (fun y => localizedGW y 0 μ) = fun _ => 0 := funext fun y => hspatial y μ
          rw [this, show pd b (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 from
            funext fun _ => pd_const 0 b, pd_const]
      have hz0' : ∀ a b μ, pd a (pd b (fun y => localizedGW y μ 0)) ![0, 1, 0, 1] = 0 :=
        fun a b μ => by
          have : (fun y => localizedGW y μ 0) = fun _ => 0 := funext fun y => hspatial' y μ
          rw [this, show pd b (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 from
            funext fun _ => pd_const 0 b, pd_const]
      have h21 : (fun y => localizedGW y 2 1) = fun y => localizedGW y 1 2 :=
        funext fun y => congrFun (congrFun (hsymm y) 1) 2
      rw [linRiemann_formula isOpen_univ hsmooth (mem_univ _) 1 0 2 0, hz0, hz0, hz0', h21]
      simp [minkowskiMat, minkowskiDiag]
    rw [hlin_eq]
    have hpd00_12 : ∀ x : Fin 4 → ℝ,
        pd 0 (pd 0 (fun y => localizedGW y 1 2)) x =
          pd 2 (pd 2 (pd 3 (pd 0 (pd 0 hertzScalar)))) x -
            pd 1 (pd 1 (pd 3 (pd 0 (pd 0 hertzScalar)))) x := by
      intro x
      have f12 : (fun y => localizedGW y 1 2) =
          fun y => pd 2 (pd 2 (pd 3 hertzScalar)) y - pd 1 (pd 1 (pd 3 hertzScalar)) y := by
        ext y; simp [localizedGW]
      have h1 : pd 0 (fun y => localizedGW y 1 2) = fun y =>
          pd 0 (pd 2 (pd 2 (pd 3 hertzScalar))) y - pd 0 (pd 1 (pd 1 (pd 3 hertzScalar))) y := by
        ext y; rw [f12]
        exact pd_sub ((hpd3_cd 2 2 3).differentiable (by simp) y)
          ((hpd3_cd 1 1 3).differentiable (by simp) y) 0
      rw [h1, pd_sub ((hpd4_cd 0 2 2 3).differentiable (by simp) x)
        ((hpd4_cd 0 1 1 3).differentiable (by simp) x)]
      have hshift : ∀ (i : Fin 4),
          pd 0 (pd 0 (pd i (pd i (pd 3 hertzScalar)))) x =
            pd i (pd i (pd 3 (pd 0 (pd 0 hertzScalar)))) x := fun i => by
        rw [hcomm1 0 i (hpd2_cd i 3), hcomm1 0 i (hpd1_cd 3), hcomm1 0 3 hΦ_cd]
        rw [hcomm1 0 i (hpd3_cd i 3 0), hcomm1 0 i (hpd2_cd 3 0), hcomm1 0 3 (hpd1_cd 0)]
      rw [hshift 2, hshift 1]
    rw [hpd00_12]
    let s : (Fin 4 → ℝ) → ℝ := fun x => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 1
    have hs_pos : ∀ x : Fin 4 → ℝ, 0 < s x := fun x => by
      dsimp [s]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
    have hs_cd : ContDiff ℝ ∞ s := by
      have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x i) := fun i =>
        (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
      exact ((((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 3).pow 2)).add contDiff_const
    have hs_along : ∀ (a : Fin 4), a ≠ 0 → ∀ (x : Fin 4 → ℝ),
        HasDerivAt (fun t : ℝ => s (x + t • (Pi.single a 1 : Fin 4 → ℝ))) (2 * x a) 0 := by
      intro a ha x
      have hc := hasDerivAt_coord_along x a
      have hall := ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)).add_const 1
      refine hall.congr_deriv ?_
      fin_cases a
      · exact (ha rfl).elim
      · simp
      · simp
      · simp
    have hs_pow_cd : ∀ k : ℕ, ContDiff ℝ ∞ (fun x => (s x)⁻¹ ^ k) := fun k =>
      (hs_cd.inv fun x => (hs_pos x).ne').pow k
    have hpd_spow : ∀ (k : ℕ) (a : Fin 4), a ≠ 0 → ∀ x,
        pd a (fun y => (s y)⁻¹ ^ (k + 1)) x =
          -2 * ((k + 1 : ℕ) : ℝ) * x a * (s x)⁻¹ ^ (k + 2) := by
      intro k a ha x
      refine pd_eq_deriv_along a ((hs_pow_cd (k + 1)).differentiable (by simp) x) ?_
      have hd := ((hs_along a ha x).inv (by simpa using (hs_pos x).ne')).pow (k + 1)
      refine hd.congr_deriv ?_
      have h2 : (s x)⁻¹ ^ (k + 2) = (s x)⁻¹ ^ k * (s x ^ 2)⁻¹ := by
        rw [pow_add, inv_pow (s x) 2]
      simp only [Pi.inv_apply, zero_smul, add_zero, Nat.add_sub_cancel, div_eq_mul_inv, h2]
      ring
    have hpd_x_spow : ∀ (k : ℕ) (a b : Fin 4), a ≠ 0 → ∀ x,
        pd a (fun y => y b * (s y)⁻¹ ^ (k + 1)) x =
          (if b = a then (s x)⁻¹ ^ (k + 1) else 0) -
            2 * ((k + 1 : ℕ) : ℝ) * x b * x a * (s x)⁻¹ ^ (k + 2) := by
      intro k a b ha x
      have hcd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y b * (s y)⁻¹ ^ (k + 1)) :=
        (ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul (hs_pow_cd (k + 1))
      refine pd_eq_deriv_along a (hcd.differentiable (by simp) x) ?_
      have hxb := hasDerivAt_coord_along x a b
      have hsp := ((hs_along a ha x).inv (by simpa using (hs_pos x).ne')).pow (k + 1)
      have hd := hxb.mul hsp
      refine hd.congr_deriv ?_
      have h2 : (s x)⁻¹ ^ (k + 2) = (s x)⁻¹ ^ k * (s x ^ 2)⁻¹ := by
        rw [pow_add, inv_pow (s x) 2]
      simp only [Pi.pow_apply, Pi.inv_apply, zero_smul, add_zero, Nat.add_sub_cancel,
        div_eq_mul_inv, h2]
      split_ifs <;> ring
    have hpd_xx_spow : ∀ (k : ℕ) (a b c : Fin 4), a ≠ 0 → b ≠ a → ∀ x,
        pd a (fun y => y b * y c * (s y)⁻¹ ^ (k + 1)) x =
          x b * ((if c = a then (s x)⁻¹ ^ (k + 1) else 0) -
            2 * ((k + 1 : ℕ) : ℝ) * x c * x a * (s x)⁻¹ ^ (k + 2)) := by
      intro k a b c ha hba x
      have hcd : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y b * y c * (s y)⁻¹ ^ (k + 1)) :=
        ((ContinuousLinearMap.proj b : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul
          (ContinuousLinearMap.proj c : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).mul (hs_pow_cd (k + 1))
      refine pd_eq_deriv_along a (hcd.differentiable (by simp) x) ?_
      have hxb : HasDerivAt (fun t : ℝ => (x + t • (Pi.single a 1 : Fin 4 → ℝ)) b) 0 0 := by
        simpa [hba] using hasDerivAt_coord_along x a b
      have hxc := hasDerivAt_coord_along x a c
      have hsp := ((hs_along a ha x).inv (by simpa using (hs_pos x).ne')).pow (k + 1)
      have hd := (hxb.mul hxc).mul hsp
      refine hd.congr_deriv ?_
      have h2 : (s x)⁻¹ ^ (k + 2) = (s x)⁻¹ ^ k * (s x ^ 2)⁻¹ := by
        rw [pow_add, inv_pow (s x) 2]
      simp only [Pi.pow_apply, Pi.inv_apply, Pi.mul_apply, zero_smul, add_zero, Nat.add_sub_cancel,
        div_eq_mul_inv, h2]
      split_ifs <;> ring
    have hΦ_t0 : ∀ y : Fin 4 → ℝ, y 0 = 0 → hertzScalar y = (s y)⁻¹ := by
      intro y hy0
      unfold hertzScalar
      rw [hy0]
      dsimp [s]
      have hpos := hs_pos y
      dsimp [s] at hpos
      field_simp [hpos.ne']
      ring
    have hpd00_eq_lap : ∀ y : Fin 4 → ℝ,
        pd 0 (pd 0 hertzScalar) y =
          pd 1 (pd 1 hertzScalar) y + pd 2 (pd 2 hertzScalar) y + pd 3 (pd 3 hertzScalar) y := by
      intro y
      have hw := hΦ_wave y
      unfold flatDalembertian at hw
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag] at hw
      norm_num at hw
      linarith
    have hpd_i_t0 : ∀ (i : Fin 4), i ≠ 0 → ∀ y : Fin 4 → ℝ, y 0 = 0 →
        pd i hertzScalar y = -2 * y i * (s y)⁻¹ ^ 2 := by
      intro i hi y hy0
      rw [pd_eq_of_eq_on_t0 (hΦ_cd.differentiable (by simp) y)
        ((hs_pow_cd 1).differentiable (by simp) y) (fun z hz => by simpa [pow_one] using hΦ_t0 z hz) hi hy0]
      simpa using hpd_spow 0 i hi y
    have hpd_ii_t0 : ∀ (i : Fin 4), i ≠ 0 → ∀ y : Fin 4 → ℝ, y 0 = 0 →
        pd i (pd i hertzScalar) y = -2 * (s y)⁻¹ ^ 2 + 8 * y i ^ 2 * (s y)⁻¹ ^ 3 := by
      intro i hi y hy0
      have hcdG : ContDiff ℝ ∞ (fun z => -2 * z i * (s z)⁻¹ ^ 2) :=
        (contDiff_const.mul (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).mul
          (hs_pow_cd 2)
      rw [pd_eq_of_eq_on_t0 ((hpd1_cd i).differentiable (by simp) y)
        (hcdG.differentiable (by simp) y) (hpd_i_t0 i hi) hi hy0]
      have hmul : (fun z => -2 * z i * (s z)⁻¹ ^ 2) = fun z => (-2 : ℝ) * (z i * (s z)⁻¹ ^ 2) := by
        ext z; ring
      have hdi : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z i * (s z)⁻¹ ^ 2) y :=
        ((ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul (hs_pow_cd 2)).differentiable
          (by simp) y
      rw [hmul, pd_const_mul (-2) hdi, hpd_x_spow 1 i i hi y]
      simp; ring
    let g1 : (Fin 4 → ℝ) → ℝ := fun y => 2 * (s y)⁻¹ ^ 2 - 8 * (s y)⁻¹ ^ 3
    have hg1_cd : ContDiff ℝ ∞ g1 :=
      (contDiff_const.mul (hs_pow_cd 2)).sub (contDiff_const.mul (hs_pow_cd 3))
    have hpd00_t0 : ∀ y : Fin 4 → ℝ, y 0 = 0 → pd 0 (pd 0 hertzScalar) y = g1 y := by
      intro y hy0
      rw [hpd00_eq_lap y, hpd_ii_t0 1 (by decide) y hy0, hpd_ii_t0 2 (by decide) y hy0,
        hpd_ii_t0 3 (by decide) y hy0]
      dsimp only [g1]
      have hs_eq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = s y - 1 := by dsimp [s]; ring
      have hne := (hs_pos y).ne'
      have : 8 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) * (s y)⁻¹ ^ 3 =
          8 * (s y)⁻¹ ^ 2 - 8 * (s y)⁻¹ ^ 3 := by
        rw [hs_eq]; field_simp [hne]
      linarith
    let g2 : (Fin 4 → ℝ) → ℝ := fun y => -8 * y 3 * (s y)⁻¹ ^ 3 + 48 * y 3 * (s y)⁻¹ ^ 4
    have hg2_cd : ContDiff ℝ ∞ g2 :=
      ((contDiff_const.mul (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).mul
        (hs_pow_cd 3)).add
        ((contDiff_const.mul (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).mul
          (hs_pow_cd 4))
    have hpd3_t0 : ∀ y : Fin 4 → ℝ, y 0 = 0 →
        pd 3 (pd 0 (pd 0 hertzScalar)) y = g2 y := by
      intro y hy0
      rw [pd_eq_of_eq_on_t0 ((hpd2_cd 0 0).differentiable (by simp) y)
        (hg1_cd.differentiable (by simp) y) hpd00_t0 (by decide) hy0]
      dsimp only [g1, g2]
      rw [pd_sub ((contDiff_const.mul (hs_pow_cd 2)).differentiable (by simp) y)
          ((contDiff_const.mul (hs_pow_cd 3)).differentiable (by simp) y),
        pd_const_mul 2 ((hs_pow_cd 2).differentiable (by simp) y),
        pd_const_mul 8 ((hs_pow_cd 3).differentiable (by simp) y),
        hpd_spow 1 3 (by decide) y, hpd_spow 2 3 (by decide) y]
      norm_num; ring
    have hpd_i3_t0 : ∀ (i : Fin 4), i = 1 ∨ i = 2 → ∀ y : Fin 4 → ℝ, y 0 = 0 →
        pd i (pd 3 (pd 0 (pd 0 hertzScalar))) y =
          48 * y 3 * y i * (s y)⁻¹ ^ 4 - 384 * y 3 * y i * (s y)⁻¹ ^ 5 := by
      intro i hi y hy0
      have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have h3i : (3 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
      rw [pd_eq_of_eq_on_t0 ((hpd3_cd 3 0 0).differentiable (by simp) y)
        (hg2_cd.differentiable (by simp) y) hpd3_t0 hi0 hy0]
      have hrew : g2 = fun z => (-8 : ℝ) * (z 3 * (s z)⁻¹ ^ 3) + 48 * (z 3 * (s z)⁻¹ ^ 4) := by
        ext z; dsimp [g2]; ring
      have hd3_3 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 3 * (s z)⁻¹ ^ 3) y :=
        ((ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul
          (hs_pow_cd 3)).differentiable (by simp) y
      have hd3_4 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 3 * (s z)⁻¹ ^ 4) y :=
        ((ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul
          (hs_pow_cd 4)).differentiable (by simp) y
      rw [hrew, pd_add (hd3_3.const_mul _) (hd3_4.const_mul _),
        pd_const_mul (-8) hd3_3, pd_const_mul 48 hd3_4,
        hpd_x_spow 2 i 3 hi0 y, hpd_x_spow 3 i 3 hi0 y]
      simp only [h3i, ↓reduceIte]
      norm_num; ring
    have hpd_ii3_t0 : ∀ (i : Fin 4), i = 1 ∨ i = 2 → ∀ y : Fin 4 → ℝ, y 0 = 0 →
        pd i (pd i (pd 3 (pd 0 (pd 0 hertzScalar)))) y =
          48 * y 3 * (s y)⁻¹ ^ 4 - 384 * y 3 * (s y)⁻¹ ^ 5 +
            (-384 * y 3 * y i ^ 2 * (s y)⁻¹ ^ 5 + 3840 * y 3 * y i ^ 2 * (s y)⁻¹ ^ 6) := by
      intro i hi y hy0
      have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have h3i : (3 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
      let g3 : (Fin 4 → ℝ) → ℝ := fun z =>
        48 * (z 3 * z i * (s z)⁻¹ ^ 4) - 384 * (z 3 * z i * (s z)⁻¹ ^ 5)
      have hg3_cd : ContDiff ℝ ∞ g3 := by
        have hxi : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z i) :=
          (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
        have hx3 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 3) :=
          (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
        exact (contDiff_const.mul ((hx3.mul hxi).mul (hs_pow_cd 4))).sub
          (contDiff_const.mul ((hx3.mul hxi).mul (hs_pow_cd 5)))
      have hg3_eq : ∀ z : Fin 4 → ℝ, z 0 = 0 →
          pd i (pd 3 (pd 0 (pd 0 hertzScalar))) z = g3 z := fun z hz => by
        rw [hpd_i3_t0 i hi z hz]; dsimp [g3]; ring
      rw [pd_eq_of_eq_on_t0 ((hpd4_cd i 3 0 0).differentiable (by simp) y)
        (hg3_cd.differentiable (by simp) y) hg3_eq hi0 hy0]
      have hxi : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z i) :=
        (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
      have hx3 : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => z 3) :=
        (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
      have hd3i4 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 3 * z i * (s z)⁻¹ ^ 4) y :=
        ((hx3.mul hxi).mul (hs_pow_cd 4)).differentiable (by simp) y
      have hd3i5 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 3 * z i * (s z)⁻¹ ^ 5) y :=
        ((hx3.mul hxi).mul (hs_pow_cd 5)).differentiable (by simp) y
      dsimp only [g3]
      rw [pd_sub (hd3i4.const_mul 48) (hd3i5.const_mul 384),
        pd_const_mul 48 hd3i4, pd_const_mul 384 hd3i5,
        hpd_xx_spow 3 i 3 i hi0 h3i y, hpd_xx_spow 4 i 3 i hi0 h3i y]
      simp only [↓reduceIte]
      norm_num; ring
    rw [hpd_ii3_t0 2 (Or.inr rfl) ![0, 1, 0, 1] rfl,
      hpd_ii3_t0 1 (Or.inl rfl) ![0, 1, 0, 1] rfl]
    dsimp only [s]
    norm_num
  exact hriem_val

private theorem localizedGW_core_properties :
    AdmissiblePerturbation localizedGW ∧
    (∀ x μ, lorenzDiv localizedGW μ x = 0) ∧
    (∀ x, metricTraceFlat localizedGW x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x = 0) ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] = 448 / 243 ∧
    (∀ g s, areaAccel localizedGW g s = 0) := by
  obtain ⟨-, -, htr, hlor, hric0, hein0⟩ := localizedGW_smooth_symm_tr_lor_ein
  have hadm := localizedGW_admissible
  have harea0 : ∀ g s, areaAccel localizedGW g s = 0 := fun g s => by
    have h := integral_linRicci_poincare_eq_neg_areaAccel hadm g s
    have hz : (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix localizedGW (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
      funext y
      have h0 : linRicciMatrix localizedGW (poincareEdgeParam g s y) = 0 := by
        ext a b; exact hric0 a b _
      simp [h0, quad]
    rw [hz, integral_zero] at h
    linarith
  exact ⟨hadm, hlor, htr, hein0, localizedGW_riemann_val, harea0⟩

end PrivateInfrastructure

section ImprovedStressTensorAndWaldShift

theorem improvementTerm_symm_and_conserved {φ : (Fin 4 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Fin 4 → ℝ) :
    (improvementTerm φ x)ᵀ = improvementTerm φ x ∧
    (∀ ν : Fin 4, flatDiv (improvementTerm φ) ν x = 0) := by
  have hψ : ContDiff ℝ ∞ (fun y => (φ y) ^ 2) := hφ.pow 2
  constructor
  · ext a b
    simp only [Matrix.transpose_apply, improvementTerm, Matrix.of_apply]
    have hη : minkowskiMat (d := 4) b a = minkowskiMat (d := 4) a b := by
      fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
    rw [hη, pd_comm isOpen_univ hψ.contDiffOn (mem_univ x) b a]
  · intro ν
    unfold flatDiv improvementTerm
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
    (∀ ν : Fin 4, flatDiv (improvedScalarStress M ξ φ) ν x = 0) := by
  have hg : IsMetricOn (fun _ : Fin 4 → ℝ => minkowskiMat (d := 4)) Set.univ :=
    ⟨isOpen_univ, fun _ _ => contDiffOn_const,
      fun _ _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag],
      fun _ _ => by rw [minkowskiMat_det_four]; norm_num⟩
  have hV : ContDiff ℝ ∞ (fun u : ℝ => M ^ 2 * u ^ 2 / 2) :=
    (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  have hT_symm : (canonicalScalarStress M φ x)ᵀ = canonicalScalarStress M φ x :=
    scalarStressEnergy_symm hg φ _ (mem_univ x)
  obtain ⟨hI_symm, hI_div⟩ := improvementTerm_symm_and_conserved hφ x
  have hT_div : ∀ ν : Fin 4, flatDiv (canonicalScalarStress M φ) ν x = 0 := by
    intro ν
    have hchr0 : ∀ a b c z, christoffel (fun _ : Fin 4 → ℝ => minkowskiMat (d := 4)) a b c z = 0 := by
      intro a b c z; simp [christoffel, pd_const]
    have hcov : ∀ z ∈ (Set.univ : Set (Fin 4 → ℝ)),
        covariantDalembertian (fun _ => minkowskiMat (d := 4)) φ z =
          deriv (fun u : ℝ => M ^ 2 * u ^ 2 / 2) (φ z) := by
      intro z _
      have hdV : deriv (fun u : ℝ => M ^ 2 * u ^ 2 / 2) (φ z) = M ^ 2 * φ z := by
        have h := (((hasDerivAt_pow 2 (φ z)).const_mul (M ^ 2)).div_const 2)
        rw [h.deriv]; ring
      rw [hdV, ← heom z]
      unfold covariantDalembertian flatDalembertian
      simp only [minkowskiMat_inv_four, hchr0, zero_mul, Finset.sum_const_zero, sub_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · intro b _ hba; rw [minkowskiMat_offdiag (Ne.symm hba), zero_mul]
      · simp
    have hdiv := scalarStressEnergy_conserved_on_shell hg hφ.contDiffOn hV hcov x (mem_univ x) ν
    rw [← hdiv]
    unfold flatDiv divergence raise canonicalScalarStress
    simp only [hchr0, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, minkowskiMat_inv_four]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hmat : (fun y => (minkowskiMat (d := 4) *
        scalarStressEnergy (fun _ => minkowskiMat) φ (fun u => M ^ 2 * u ^ 2 / 2) y) μ ν) =
        fun y => minkowskiMat (d := 4) μ μ *
          scalarStressEnergy (fun _ => minkowskiMat) φ (fun u => M ^ 2 * u ^ 2 / 2) y μ ν := by
      ext y
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single μ]
      · intro b _ hb; rw [minkowskiMat_offdiag (Ne.symm hb), zero_mul]
      · simp
    rw [hmat, pd_const_mul _ ((scalarStressEnergy_smooth hg hφ.contDiffOn hV).apply_differentiableAt
      isOpen_univ (mem_univ x) μ ν)]
  constructor
  · simp only [improvedScalarStress, Matrix.transpose_add, Matrix.transpose_smul, hT_symm, hI_symm]
  · intro ν
    have hTs := scalarStressEnergy_smooth hg hφ.contDiffOn hV
    have hIs : Smooth Set.univ (improvementTerm φ) := fun a b => by
      have hψ : ContDiffOn ℝ ∞ (fun y => (φ y) ^ 2) Set.univ := (hφ.pow 2).contDiffOn
      have hbox : ContDiffOn ℝ ∞ (flatDalembertian (fun y => (φ y) ^ 2)) Set.univ :=
        ContDiffOn.sum fun c _ => contDiffOn_const.mul
          (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ c) c)
      exact (contDiffOn_const.mul hbox).sub (smooth_pd isOpen_univ (smooth_pd isOpen_univ hψ b) a)
    unfold flatDiv improvedScalarStress
    have hterm : ∀ μ : Fin 4,
        pd μ (fun y => canonicalScalarStress M φ y μ ν + ξ * improvementTerm φ y μ ν) x =
        pd μ (fun y => canonicalScalarStress M φ y μ ν) x +
          ξ * pd μ (fun y => improvementTerm φ y μ ν) x := fun μ => by
      have hTd : DifferentiableAt ℝ (fun y => canonicalScalarStress M φ y μ ν) x :=
        hTs.apply_differentiableAt isOpen_univ (mem_univ x) μ ν
      have hId : DifferentiableAt ℝ (fun y => improvementTerm φ y μ ν) x :=
        hIs.apply_differentiableAt isOpen_univ (mem_univ x) μ ν
      rw [pd_add hTd (hId.const_mul ξ), pd_const_mul ξ hId]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        pd μ (fun y => canonicalScalarStress M φ y μ ν) x = 0 := hT_div ν
    have h2 : ∑ μ : Fin 4, minkowskiMat (d := 4) μ μ *
        (ξ * pd μ (fun y => improvementTerm φ y μ ν) x) =
        ξ * flatDiv (improvementTerm φ) ν x := by
      unfold flatDiv; rw [Finset.mul_sum]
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
    simp only [Matrix.transpose_apply, conformalPerturb, Matrix.smul_apply, smul_eq_mul]
    have hη : minkowskiMat (d := 4) e a = minkowskiMat (d := 4) a e := by
      fin_cases a <;> fin_cases e <;> simp [minkowskiMat, minkowskiDiag]
    rw [hη]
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

theorem conformalPerturb_area_and_accel {G ξ : ℝ} (hG : G ≠ 0)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (g : PoincareCover) (s : ℝ) :
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    (∀ x, linEinsteinMatrix hconf x = (8 * Real.pi * G) • (ξ • improvementTerm φ x)) ∧
    firstOrderArea hconf g s / (4 * G) = waldCorrection ξ φ g s ∧
    areaAccel hconf g s / (4 * G) = waldCorrectionAccel ξ φ g s := by
  intro hconf
  have hψ : ContDiff ℝ ∞ (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) :=
    contDiff_const.mul (hφ.pow 2)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext b d
    simp only [linEinsteinMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, improvementTerm]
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
  · unfold firstOrderArea waldCorrection
    have hfun : (fun y : Fin 2 → ℝ =>
        pullbackPerturbation g hconf (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g hconf (stdEdgeParam s y) 3 3) =
        fun y => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g s y)) ^ 2 := by
      funext y
      rw [pullbackPerturbation_conformal]
      simp [conformalPerturb, minkowskiMat, minkowskiDiag, poincareEdgeParam]
      ring
    rw [hfun, integral_const_mul]
    field_simp [hG]
    ring
  · unfold areaAccel waldCorrectionAccel
    have hfun : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ =>
          pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
            pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3)) s) =
        fun y => (16 * Real.pi * G * ξ) *
          deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s := by
      funext y
      have hinner : (fun τ : ℝ =>
          pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
            pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3) =
          fun τ => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g τ y)) ^ 2 := by
        funext τ
        rw [pullbackPerturbation_conformal]
        simp [conformalPerturb, minkowskiMat, minkowskiDiag, poincareEdgeParam]
        ring
      rw [hinner]
      have hd1 : deriv (fun τ : ℝ => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g τ y)) ^ 2) =
          fun τ => (16 * Real.pi * G * ξ) *
            deriv (fun u : ℝ => (φ (poincareEdgeParam g u y)) ^ 2) τ :=
        funext fun τ => deriv_const_mul_field _
      rw [hd1, deriv_const_mul_field]
    rw [hfun, integral_const_mul]
    field_simp [hG]
    ring

theorem wald_corrected_plane_identity {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (g : PoincareCover) (s : ℝ)
    (hintT : Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (hint2 : Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) :
    entropyAccel M φ g s + (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) =
      -(1 / (4 * G)) *
        ∫ y : Fin 2 → ℝ,
          quad (linEinsteinMatrix h (poincareEdgeParam g s y) -
              (8 * Real.pi * G) • improvedScalarStress M ξ φ (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g) := by
  have hk0 : quad (minkowskiMat (d := 4)) (poincareNullDir g) (poincareNullDir g) = 0 :=
    quad_minkowskiMat_poincareNullDir g
  have hI_pt : ∀ y : Fin 2 → ℝ,
      quad (improvementTerm φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
      -(deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s) := by
    intro y
    rw [deriv_deriv_poincareEdge (hφ.pow 2) g y s]
    have hmat : improvementTerm φ (poincareEdgeParam g s y) =
        flatDalembertian (fun z => (φ z) ^ 2) (poincareEdgeParam g s y) • minkowskiMat (d := 4) -
        Matrix.of (fun a b => pd a (pd b (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y)) := by
      ext a b; simp [improvementTerm, mul_comm]
    rw [hmat]
    unfold quad
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : poincareNullDir g ⬝ᵥ (minkowskiMat (d := 4) *ᵥ poincareNullDir g) = 0 := hk0
    rw [h1, mul_zero, zero_sub]
    apply congrArg Neg.neg
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)) := by
    obtain ⟨C, hC⟩ := pullbackPerturbation_plane_deriv_decay hh g s
    have hC_nn : 0 ≤ C := by
      have h0 := (hC 0 0 0 0 0).1
      simp only [norm_zero, add_zero, one_pow, div_one] at h0
      exact (abs_nonneg _).trans h0
    set h' := pullbackPerturbation g h
    have hh' := pullbackPerturbation_smooth g hh.smooth
    have heq : (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g)) =
        fun y => quad (linRicciMatrix h' (stdEdgeParam s y)) stdNullVec stdNullVec :=
      funext fun y => (quad_linRicci_pullbackPerturbation g hh.smooth s y).symm
    rw [heq]
    have hstd_cd : ContDiff ℝ ∞ (stdEdgeParam s) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
      · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    have hrc : ∀ b d : Fin 4, Continuous (fun y : Fin 2 → ℝ =>
        linRicci h' b d (stdEdgeParam s y)) := fun b d => by
      have hfun : (fun y : Fin 2 → ℝ => linRicci h' b d (stdEdgeParam s y)) = fun y =>
          ∑ a : Fin 4, 1 / 2 * minkowskiMat a a *
            (pd a (pd b (fun z => h' z d a)) (stdEdgeParam s y) -
              pd a (pd a (fun z => h' z d b)) (stdEdgeParam s y) -
              pd d (pd b (fun z => h' z a a)) (stdEdgeParam s y) +
              pd d (pd a (fun z => h' z a b)) (stdEdgeParam s y)) := by
        ext y
        unfold linRicci
        exact Finset.sum_congr rfl fun a _ =>
          linRiemann_formula isOpen_univ hh' (mem_univ _) a b a d
      rw [hfun]
      have hp : ∀ u v i j, Continuous (fun y : Fin 2 → ℝ =>
          pd u (pd v (fun z => h' z i j)) (stdEdgeParam s y)) := fun u v i j =>
        (contDiffOn_univ.mp (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hh' i j) v) u)).continuous.comp
          hstd_cd.continuous
      refine cont_sum Finset.univ fun a _ => continuous_const.mul ?_
      exact (((hp a b d a).sub (hp a a d b)).sub (hp d b a a)).add (hp d a a b)
    have hlhs : ∀ y : Fin 2 → ℝ, quad (linRicciMatrix h' (stdEdgeParam s y)) stdNullVec stdNullVec =
        linRicci h' 0 0 (stdEdgeParam s y) + linRicci h' 0 1 (stdEdgeParam s y) +
        linRicci h' 1 0 (stdEdgeParam s y) + linRicci h' 1 1 (stdEdgeParam s y) := fun y => by
      simp [quad, linRicciMatrix, stdNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix h' (stdEdgeParam s y)) stdNullVec stdNullVec) := by
      simp_rw [hlhs]
      exact (((hrc 0 0).add (hrc 0 1)).add (hrc 1 0)).add (hrc 1 1)
    refine integrable_of_bound_inv_cube hcont (C := 32 * C) fun y => ?_
    have hrb : ∀ b d : Fin 4, |linRicci h' b d (stdEdgeParam s y)| ≤ 8 * C / (1 + ‖y‖) ^ 3 := by
      intro b d
      unfold linRicci
      calc |∑ a : Fin 4, linRiemann h' a b a d (stdEdgeParam s y)|
          ≤ ∑ a : Fin 4, |linRiemann h' a b a d (stdEdgeParam s y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin 4, (2 * C / (1 + ‖y‖) ^ 3) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [linRiemann_formula isOpen_univ hh' (mem_univ _) a b a d]
            have b1 := (hC y d a a b).2; have b2 := (hC y d b a a).2
            have b3 := (hC y a a d b).2; have b4 := (hC y a b d a).2
            have hη : |minkowskiMat (d := 4) a a| = 1 := by
              fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hη, mul_one]
            rw [abs_le] at b1 b2 b3 b4
            have hsum : |pd a (pd b (fun z => h' z d a)) (stdEdgeParam s y) -
                pd a (pd a (fun z => h' z d b)) (stdEdgeParam s y) -
                pd d (pd b (fun z => h' z a a)) (stdEdgeParam s y) +
                pd d (pd a (fun z => h' z a b)) (stdEdgeParam s y)| ≤
                4 * (C / (1 + ‖y‖) ^ 3) := by
              rw [abs_le]; constructor <;> linarith
            linarith [show 2 * C / (1 + ‖y‖) ^ 3 = 2 * (C / (1 + ‖y‖) ^ 3) by ring]
        _ = 8 * C / (1 + ‖y‖) ^ 3 := by simp [Finset.sum_const]; ring
    rw [hlhs y]
    have r1 := hrb 0 0; have r2 := hrb 0 1; have r3 := hrb 1 0; have r4 := hrb 1 1
    have h32 : 32 * C / (1 + ‖y‖) ^ 3 = 4 * (8 * C / (1 + ‖y‖) ^ 3) := by ring
    rw [h32, abs_le]
    rw [abs_le] at r1 r2 r3 r4
    constructor <;> linarith
  have hdiff_pt : ∀ y : Fin 2 → ℝ,
      quad (linEinsteinMatrix h (poincareEdgeParam g s y) -
          (8 * Real.pi * G) • improvedScalarStress M ξ φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) -
      (8 * Real.pi * G) * quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) +
      (8 * Real.pi * G * ξ) *
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s := by
    intro y
    have hlin : quad (linEinsteinMatrix h (poincareEdgeParam g s y) -
          (8 * Real.pi * G) • improvedScalarStress M ξ φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
        quad (linEinsteinMatrix h (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g) -
        (8 * Real.pi * G) * (quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
          (poincareNullDir g) (poincareNullDir g) +
          ξ * quad (improvementTerm φ (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g)) := by
      unfold quad improvedScalarStress
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [hlin, quad_linEinstein_eq_linRicci_null h _ _ hk0, hI_pt y]
    ring
  simp_rw [hdiff_pt]
  have hsub_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g) -
        (8 * Real.pi * G) *
          quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g)) :=
    hR_int.sub (hintT.const_mul _)
  rw [integral_add hsub_int (hint2.const_mul _),
    integral_sub hR_int (hintT.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_linRicci_poincare_eq_neg_areaAccel hh g s]
  unfold entropyAccel waldCorrectionAccel
  field_simp [hG.ne']
  ring

theorem wald_corrected_plane_identity_witness :
    let φ := cutMassiveWave 1 one_pos
    let M := 2 * Real.pi * 1
    AdmissiblePerturbation localizedGW ∧
    ContDiff ℝ ∞ φ ∧
    Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam (0, 1) 0 y))
        (poincareNullDir (0, 1)) (poincareNullDir (0, 1))) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam (0, 1) τ y)) ^ 2)) 0) ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] ≠ 0 ∧
    canonicalScalarStress M φ 0 ≠ 0 := by
  intro φ M
  obtain ⟨hgw_adm, -, -, -, hgw_riem, -⟩ := localizedGW_core_properties
  have hφ : ContDiff ℝ ∞ φ := contDiff_cutMassiveWave 1 one_pos
  have hT_int : Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam (0, 1) 0 y))
        (poincareNullDir (0, 1)) (poincareNullDir (0, 1))) := by
    have heq : (fun y : Fin 2 → ℝ =>
        quad (canonicalScalarStress M φ (poincareEdgeParam (0, 1) 0 y))
          (poincareNullDir (0, 1)) (poincareNullDir (0, 1))) =
        fun y => 4 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2 := by
      funext y
      rw [quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir (0, 1))]
      have hpe : poincareEdgeParam (0, 1) 0 y = stdEdgeParam 0 y := by
        simp [poincareEdgeParam, lorentzAction]
      have hpd_dir : poincareNullDir (0, 1) = stdNullVec := by
        simp [poincareNullDir, lorentzAction]
      rw [hpe, hpd_dir]
      obtain ⟨hp0, hp1, -, -⟩ := pd_cutMassiveWave_zero_slice 1 one_pos (stdEdgeParam 0 y) rfl
      dsimp only [φ]
      simp only [Fin.sum_univ_four, stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, zero_mul, add_zero, hp0, hp1]
      change (2 * Real.pi * compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2 = _
      ring
    rw [heq]
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        4 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2) := by
      refine continuous_const.mul ((compactBumpSpatial.continuous.comp ?_).pow 2)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1)
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        4 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) 2) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hnorm : 2 ≤ ‖(WithLp.toLp 2 ![0, y 0, y 1] : Momentum)‖ := by
        have hy_le : ‖y‖ ≤ ‖(WithLp.toLp 2 ![0, y 0, y 1] : Momentum)‖ := by
          refine norm_fin2_le_of_coords (norm_nonneg _) ?_ ?_
          · simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![0, y 0, y 1] : Momentum) 1
          · simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![0, y 0, y 1] : Momentum) 2
        linarith
      rw [compactBumpSpatial_eq_zero_of_norm_ge_two hnorm] at hy
      simp at hy
    exact hcont.integrable_of_hasCompactSupport hcs
  have h2_int : Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam (0, 1) τ y)) ^ 2)) 0) := by
    have heq : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam (0, 1) τ y)) ^ 2)) 0) =
        fun y => 2 * quad (canonicalScalarStress M φ (poincareEdgeParam (0, 1) 0 y))
          (poincareNullDir (0, 1)) (poincareNullDir (0, 1)) := by
      funext y
      have hpe : ∀ τ, poincareEdgeParam (0, 1) τ y = stdEdgeParam τ y := fun τ => by
        simp [poincareEdgeParam, lorentzAction]
      simp_rw [hpe]
      rw [deriv_deriv_sq_cutMassiveWave_zero 1 one_pos y,
        quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir (0, 1))]
      have hpd_dir : poincareNullDir (0, 1) = stdNullVec := by
        simp [poincareNullDir, lorentzAction]
      rw [hpd_dir]
      obtain ⟨hp0, hp1, -, -⟩ := pd_cutMassiveWave_zero_slice 1 one_pos (stdEdgeParam 0 y) rfl
      dsimp only [φ]
      simp only [Fin.sum_univ_four, stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, one_mul, zero_mul, add_zero, hp0, hp1]
      change 8 * Real.pi ^ 2 * compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1]) ^ 2 =
        2 * (2 * Real.pi * compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2
      ring
    rw [heq]
    exact hT_int.const_mul 2
  have hT0 : canonicalScalarStress M φ 0 ≠ 0 := by
    intro h0
    have hq := congrArg (fun B => quad B stdNullVec stdNullVec) h0
    rw [quad_canonicalScalarStress_null quad_minkowskiMat_stdNullVec] at hq
    obtain ⟨hp0, hp1, -, -⟩ := pd_cutMassiveWave_zero_slice 1 one_pos 0 rfl
    dsimp only [φ] at hq
    simp only [Fin.sum_univ_four, stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, zero_mul, add_zero, hp0, hp1, Pi.zero_apply, quad,
      Matrix.zero_mulVec, dotProduct_zero] at hq
    have hzero : (WithLp.toLp 2 ![0, 0, 0] : Momentum) = 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
    rw [hzero, compactBumpSpatial_zero_eq_one, mul_one] at hq
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    linarith
  exact ⟨hgw_adm, hφ, hT_int, h2_int, by rw [hgw_riem]; norm_num, hT0⟩

theorem improved_tensor_plane_discrepancy {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (g : PoincareCover) (s : ℝ)
    (hintT : Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (hint2 : Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s))
    (heq : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) :
    entropyAccel M φ g s + areaAccel h g s / (4 * G) = waldCorrectionAccel ξ φ g s ∧
    entropyAccel M φ g s + (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0 := by
  have hid := wald_corrected_plane_identity (M := M) (ξ := ξ) hG hh hφ g s hintT hint2
  have hzero : (fun y : Fin 2 → ℝ =>
      quad (linEinsteinMatrix h (poincareEdgeParam g s y) -
          (8 * Real.pi * G) • improvedScalarStress M ξ φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
    funext y
    rw [heq, sub_self]
    simp [quad]
  rw [hzero, integral_zero, mul_zero] at hid
  exact ⟨by linarith, hid⟩

private theorem vanish_stdEdge_outside_ball_of_cone {ψ : (Fin 4 → ℝ) → ℝ}
    (hvanish : ∀ z : Fin 4 → ℝ,
      2 + |z 0| < ‖(WithLp.toLp 2 ![z 1, z 2, z 3] : Momentum)‖ → ψ z = 0) :
    ∀ τ ∈ Metric.ball (0 : ℝ) 1, ∀ y : Fin 2 → ℝ, 4 < ‖y‖ →
      (ψ (stdEdgeParam τ y)) ^ 2 = 0 ∧
      nullDeriv (fun z => (ψ z) ^ 2) (stdEdgeParam τ y) = 0 ∧
      nullDeriv (nullDeriv (fun z => (ψ z) ^ 2)) (stdEdgeParam τ y) = 0 := by
  intro τ hτ y hy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
  have hcone : 2 + |stdEdgeParam τ y 0| <
      ‖(WithLp.toLp 2 ![stdEdgeParam τ y 1, stdEdgeParam τ y 2, stdEdgeParam τ y 3] : Momentum)‖ := by
    have hy_le : ‖y‖ ≤ ‖(WithLp.toLp 2 ![τ, y 0, y 1] : Momentum)‖ := by
      refine norm_fin2_le_of_coords (norm_nonneg _) ?_ ?_
      · simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![τ, y 0, y 1] : Momentum) 1
      · simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![τ, y 0, y 1] : Momentum) 2
    change 2 + |τ| < ‖(WithLp.toLp 2 ![τ, y 0, y 1] : Momentum)‖
    linarith
  set U : Set (Fin 4 → ℝ) := {z | 2 + |z 0| < ‖(WithLp.toLp 2 ![z 1, z 2, z 3] : Momentum)‖}
  have hUopen : IsOpen U := by
    refine isOpen_lt (continuous_const.add (continuous_apply 0).abs) ?_
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_apply 1
      · exact continuous_apply 2
      · exact continuous_apply 3))
  have hψ2U : ∀ z ∈ U, (ψ z) ^ 2 = 0 := fun z hz => by rw [hvanish z hz]; ring
  have hnd1U : ∀ z ∈ U, nullDeriv (fun w => (ψ w) ^ 2) z = 0 := fun z hz => by
    unfold nullDeriv
    rw [pd_congr hUopen hψ2U hz 0, pd_congr hUopen hψ2U hz 1, pd_const, pd_const, add_zero]
  refine ⟨hψ2U _ hcone, hnd1U _ hcone, ?_⟩
  have hnd2_eq : nullDeriv (nullDeriv (fun w => (ψ w) ^ 2)) (stdEdgeParam τ y) =
      pd 0 (nullDeriv (fun w => (ψ w) ^ 2)) (stdEdgeParam τ y) +
      pd 1 (nullDeriv (fun w => (ψ w) ^ 2)) (stdEdgeParam τ y) := rfl
  rw [hnd2_eq, pd_congr hUopen hnd1U hcone 0, pd_congr hUopen hnd1U hcone 1,
    pd_const, pd_const, add_zero]

private theorem hasDerivAt_integral_stdEdge_of_ball_vanish {g : (Fin 4 → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hvan : ∀ τ ∈ Metric.ball (0 : ℝ) 1, ∀ y : Fin 2 → ℝ, 4 < ‖y‖ →
      g (stdEdgeParam τ y) = 0 ∧ nullDeriv g (stdEdgeParam τ y) = 0)
    (τ : ℝ) (hτ : τ ∈ Metric.ball (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => ∫ y : Fin 2 → ℝ, g (stdEdgeParam u y))
      (∫ y : Fin 2 → ℝ, nullDeriv g (stdEdgeParam τ y)) τ := by
  have hnd : ContDiff ℝ ∞ (nullDeriv g) :=
    (contDiffOn_univ.mp (smooth_pd isOpen_univ hg.contDiffOn 0)).add
      (contDiffOn_univ.mp (smooth_pd isOpen_univ hg.contDiffOn 1))
  have hstd_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) => stdEdgeParam p.1 p.2) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd
    · exact (continuous_apply 1).comp continuous_snd
  have hstd_slice : ∀ u : ℝ, Continuous (stdEdgeParam u) := fun u =>
    hstd_cont.comp (continuous_const.prodMk continuous_id)
  have hKcomp : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) 4) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hKcomp.exists_bound_of_continuousOn
    (hnd.continuous.comp hstd_cont).continuousOn
  have hbd_int : Integrable
      (Set.indicator (Metric.closedBall (0 : Fin 2 → ℝ) 4) (fun _ => max B 0)) :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hsub_ball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 τ := Metric.isOpen_ball.mem_nhds hτ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => g (stdEdgeParam u y))
    (F' := fun u y => nullDeriv g (stdEdgeParam u y))
    hsub_ball
    (Eventually.of_forall fun u => (hg.continuous.comp (hstd_slice u)).aestronglyMeasurable)
    ?_
    ((hnd.continuous.comp (hstd_slice τ)).aestronglyMeasurable)
    (Eventually.of_forall fun y u hu => ?_)
    hbd_int
    (Eventually.of_forall fun y u _ => hasDerivAt_stdEdge hg y u)).2
  · have hcont : Continuous (fun y : Fin 2 → ℝ => g (stdEdgeParam τ y)) :=
      hg.continuous.comp (hstd_slice τ)
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ => g (stdEdgeParam τ y)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) ?_
      intro y hy; rw [Function.mem_support] at hy; rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt; exact hy (hvan τ hτ y hgt).1
    exact hcont.integrable_of_hasCompactSupport hcs
  · by_cases hy : y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 4
    · rw [Set.indicator_of_mem hy]
      exact (hB (u, y) ⟨Metric.ball_subset_closedBall hu, hy⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy]
      have hgt : 4 < ‖y‖ := by rw [Metric.mem_closedBall, dist_zero_right] at hy; linarith
      rw [(hvan u hu y hgt).2, norm_zero]

private theorem deriv_deriv_integral_sq_of_outside_cone {ψ : (Fin 4 → ℝ) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hvanish : ∀ z : Fin 4 → ℝ,
      2 + |z 0| < ‖(WithLp.toLp 2 ![z 1, z 2, z 3] : Momentum)‖ → ψ z = 0) :
    deriv (deriv (fun τ : ℝ => ∫ y : Fin 2 → ℝ, (ψ (stdEdgeParam τ y)) ^ 2)) 0 =
      ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (ψ (stdEdgeParam τ y)) ^ 2)) 0 := by
  have hψ2 : ContDiff ℝ ∞ (fun z => (ψ z) ^ 2) := hψ.pow 2
  have hnd1 : ContDiff ℝ ∞ (nullDeriv (fun z => (ψ z) ^ 2)) :=
    (contDiffOn_univ.mp (smooth_pd isOpen_univ hψ2.contDiffOn 0)).add
      (contDiffOn_univ.mp (smooth_pd isOpen_univ hψ2.contDiffOn 1))
  have hball := vanish_stdEdge_outside_ball_of_cone hvanish
  have hderiv1 : ∀ τ ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => ∫ y : Fin 2 → ℝ, (ψ (stdEdgeParam u y)) ^ 2)
        (∫ y : Fin 2 → ℝ, nullDeriv (fun z => (ψ z) ^ 2) (stdEdgeParam τ y)) τ :=
    fun τ hτ => hasDerivAt_integral_stdEdge_of_ball_vanish hψ2
      (fun u hu y hy => ⟨(hball u hu y hy).1, (hball u hu y hy).2.1⟩) τ hτ
  have hderiv2 : HasDerivAt
      (fun u : ℝ => ∫ y : Fin 2 → ℝ, nullDeriv (fun z => (ψ z) ^ 2) (stdEdgeParam u y))
      (∫ y : Fin 2 → ℝ, nullDeriv (nullDeriv (fun z => (ψ z) ^ 2)) (stdEdgeParam 0 y)) 0 :=
    hasDerivAt_integral_stdEdge_of_ball_vanish hnd1
      (fun u hu y hy => ⟨(hball u hu y hy).2.1, (hball u hu y hy).2.2⟩) 0 (Metric.mem_ball_self one_pos)
  have hderiv_ev : deriv (fun u : ℝ => ∫ y : Fin 2 → ℝ, (ψ (stdEdgeParam u y)) ^ 2) =ᶠ[𝓝 (0 : ℝ)]
      fun u : ℝ => ∫ y : Fin 2 → ℝ, nullDeriv (fun z => (ψ z) ^ 2) (stdEdgeParam u y) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu
    exact (hderiv1 u hu).deriv
  rw [hderiv_ev.deriv_eq, hderiv2.deriv]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact (deriv_deriv_stdEdge hψ2 y 0).symm

private theorem deriv_deriv_integral_sq_cutMassiveWave_zero (m : ℝ) (hm : 0 < m) :
    deriv (deriv (fun τ : ℝ => ∫ y : Fin 2 → ℝ, (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2)) 0 =
      ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2)) 0 :=
  deriv_deriv_integral_sq_of_outside_cone (contDiff_cutMassiveWave m hm)
    fun _ hz => cutMassiveWave_eq_zero_of_outside_cone m hm hz

theorem improved_tensor_plain_area_equivalence_fails_concrete
    {m G ξ : ℝ} (hm : 0 < m) (hG : 0 < G) (hξ : ξ ≠ 0) :
    let φ := cutMassiveWave m hm
    let M := 2 * Real.pi * m
    let hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
    ContDiff ℝ ∞ φ ∧
    (∀ x, flatDalembertian φ x = M ^ 2 * φ x) ∧
    (∀ g s, HasCompactSupport (fun y : Fin 2 → ℝ => φ (poincareEdgeParam g s y))) ∧
    quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec = 4 * Real.pi ^ 2 ∧
    quad (improvementTerm φ 0) stdNullVec stdNullVec = -(8 * Real.pi ^ 2) ∧
    0 < ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (φ (stdEdgeParam τ y)) ^ 2)) 0 ∧
    waldCorrectionAccel ξ φ (0, 1) 0 ≠ 0 ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) →
      entropyAccel M φ (0, 1) 0 + areaAccel h (0, 1) 0 / (4 * G) ≠ 0) ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      (∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • canonicalScalarStress M φ x) →
      (∀ g s, entropyAccel M φ g s + areaAccel h g s / (4 * G) = 0) ∧
      linEinsteinMatrix h 0 ≠ (8 * Real.pi * G) • improvedScalarStress M ξ φ 0) ∧
    (Smooth Set.univ hconf ∧ (∀ x, (hconf x)ᵀ = hconf x) ∧
      (∀ x, linEinsteinMatrix hconf x = (8 * Real.pi * G) • (ξ • improvementTerm φ x)) ∧
      areaAccel hconf (0, 1) 0 / (4 * G) ≠ 0 ∧
      deriv (deriv (firstOrderArea hconf (0, 1))) 0 = areaAccel hconf (0, 1) 0 ∧
      (∀ g s, areaAccel hconf g s / (4 * G) - waldCorrectionAccel ξ φ g s = 0)) := by
  intro φ M hconf
  have hφ : ContDiff ℝ ∞ φ := contDiff_cutMassiveWave m hm
  have hkg : ∀ x, flatDalembertian φ x = M ^ 2 * φ x := cutMassiveWave_kleinGordon m hm
  have hcs_edge : ∀ g s, HasCompactSupport (fun y : Fin 2 → ℝ => φ (poincareEdgeParam g s y)) :=
    cutMassiveWave_hasCompactSupport_on_edge m hm
  have hzero3 : (WithLp.toLp 2 ![0, 0, 0] : Momentum) = 0 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  have hT0 : quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec = 4 * Real.pi ^ 2 := by
    rw [quad_canonicalScalarStress_null quad_minkowskiMat_stdNullVec]
    obtain ⟨hp0, hp1, -, -⟩ := pd_cutMassiveWave_zero_slice m hm 0 rfl
    dsimp only [φ]
    simp only [Fin.sum_univ_four, stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, zero_mul, add_zero, hp0, hp1, Pi.zero_apply,
      hzero3, compactBumpSpatial_zero_eq_one, mul_one]
    ring
  have hI0 : quad (improvementTerm φ 0) stdNullVec stdNullVec = -(8 * Real.pi ^ 2) := by
    have hstd0 : stdEdgeParam 0 (0 : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i <;> rfl
    have hpd_dir : poincareNullDir (0, 1) = stdNullVec := by
      simp [poincareNullDir, lorentzAction]
    have hmat : improvementTerm φ 0 =
        flatDalembertian (fun z => (φ z) ^ 2) 0 • minkowskiMat (d := 4) -
        Matrix.of (fun a b => pd a (pd b (fun z => (φ z) ^ 2)) 0) := by
      ext a b; simp [improvementTerm, mul_comm]
    rw [hmat]
    unfold quad
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h1 : stdNullVec ⬝ᵥ (minkowskiMat (d := 4) *ᵥ stdNullVec) = 0 :=
      quad_minkowskiMat_stdNullVec
    rw [h1, mul_zero, zero_sub]
    have h2 := deriv_deriv_poincareEdge (hφ.pow 2) (0, 1) 0 0
    have hpe_all : ∀ τ, poincareEdgeParam (0, 1) τ 0 = stdEdgeParam τ 0 := fun τ => by
      simp [poincareEdgeParam, lorentzAction]
    simp_rw [hpe_all, hstd0, hpd_dir] at h2
    dsimp only [φ] at h2 ⊢
    rw [deriv_deriv_sq_cutMassiveWave_zero m hm 0] at h2
    have hsum : stdNullVec ⬝ᵥ
        (Matrix.of (fun a b => pd a (pd b (fun z => (cutMassiveWave m hm z) ^ 2)) 0) *ᵥ stdNullVec) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          stdNullVec a * stdNullVec b * pd a (pd b (fun z => (cutMassiveWave m hm z) ^ 2)) 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, ← h2]
    change -(8 * Real.pi ^ 2 * compactBumpSpatial (WithLp.toLp 2 ![0, 0, 0]) ^ 2) = _
    rw [hzero3, compactBumpSpatial_zero_eq_one]
    ring
  have hpos_int : 0 < ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (φ (stdEdgeParam τ y)) ^ 2)) 0 := by
    dsimp only [φ]
    simp_rw [deriv_deriv_sq_cutMassiveWave_zero m hm]
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        8 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2) := by
      refine continuous_const.mul ((compactBumpSpatial.continuous.comp ?_).pow 2)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1)
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        8 * Real.pi ^ 2 * (compactBumpSpatial (WithLp.toLp 2 ![0, y 0, y 1])) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) 2) ?_
      intro y hy
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hnorm : 2 ≤ ‖(WithLp.toLp 2 ![0, y 0, y 1] : Momentum)‖ := by
        have hy_le : ‖y‖ ≤ ‖(WithLp.toLp 2 ![0, y 0, y 1] : Momentum)‖ := by
          refine norm_fin2_le_of_coords (norm_nonneg _) ?_ ?_
          · simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![0, y 0, y 1] : Momentum) 1
          · simpa [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![0, y 0, y 1] : Momentum) 2
        linarith
      rw [compactBumpSpatial_eq_zero_of_norm_ge_two hnorm] at hy
      simp at hy
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont
      (hcont.integrable_of_hasCompactSupport hcs) (fun y => by positivity) ?_
    change 8 * Real.pi ^ 2 * compactBumpSpatial (WithLp.toLp 2 ![0, 0, 0]) ^ 2 ≠ 0
    rw [hzero3, compactBumpSpatial_zero_eq_one]
    positivity
  have hwald_ne : waldCorrectionAccel ξ φ (0, 1) 0 ≠ 0 := by
    unfold waldCorrectionAccel
    have hpe : ∀ τ y, poincareEdgeParam (0, 1) τ y = stdEdgeParam τ y := fun τ y => by
      simp [poincareEdgeParam, lorentzAction]
    simp_rw [hpe]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ) hpos_int.ne'
  have hint_all := cutMassiveWave_stress_and_sq_integrable m hm
  have hconf_props := conformalPerturb_area_and_accel (ξ := ξ) hG.ne' hφ
  have hconf_deriv : deriv (deriv (firstOrderArea hconf (0, 1))) 0 = areaAccel hconf (0, 1) 0 := by
    have hpe : ∀ τ y, poincareEdgeParam (0, 1) τ y = stdEdgeParam τ y := fun τ y => by
      simp [poincareEdgeParam, lorentzAction]
    have hA_eq : firstOrderArea hconf (0, 1) =
        fun τ => (8 * Real.pi * G * ξ) * ∫ y : Fin 2 → ℝ, (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2 := by
      ext τ
      have h := (hconf_props (0, 1) τ).2.1
      unfold waldCorrection at h
      simp_rw [hpe] at h
      have hG0 : 4 * G ≠ 0 := by positivity
      have := (div_eq_iff hG0).mp h
      linarith
    have hAA_eq : areaAccel hconf (0, 1) 0 =
        (8 * Real.pi * G * ξ) *
          ∫ y : Fin 2 → ℝ, deriv (deriv (fun τ : ℝ => (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2)) 0 := by
      have h := (hconf_props (0, 1) 0).2.2
      unfold waldCorrectionAccel at h
      simp_rw [hpe] at h
      have hG0 : 4 * G ≠ 0 := by positivity
      have := (div_eq_iff hG0).mp h
      linarith
    rw [hA_eq, hAA_eq]
    have hd1 : deriv (fun τ : ℝ => (8 * Real.pi * G * ξ) *
          ∫ y : Fin 2 → ℝ, (cutMassiveWave m hm (stdEdgeParam τ y)) ^ 2) =
        fun τ => (8 * Real.pi * G * ξ) *
          deriv (fun u : ℝ => ∫ y : Fin 2 → ℝ, (cutMassiveWave m hm (stdEdgeParam u y)) ^ 2) τ :=
      funext fun τ => deriv_const_mul_field _
    rw [hd1, deriv_const_mul_field, deriv_deriv_integral_sq_cutMassiveWave_zero m hm]
  refine ⟨hφ, hkg, hcs_edge, hT0, hI0, hpos_int, hwald_ne, ?_, ?_, ?_⟩
  · intro h hh heq
    have hdisc := (improved_tensor_plane_discrepancy hG hh hφ (0, 1) 0
      (hint_all (0, 1) 0).1 (hint_all (0, 1) 0).2 heq).1
    rw [hdisc]
    exact hwald_ne
  · intro h hh heq
    constructor
    · intro g s
      have heq0 : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M 0 φ x := by
        intro x; rw [heq x]; simp [improvedScalarStress]
      have hdisc := (improved_tensor_plane_discrepancy hG hh hφ g s
        (hint_all g s).1 (hint_all g s).2 heq0).1
      rw [hdisc]
      simp [waldCorrectionAccel]
    · intro himp
      have h0 := (heq 0).symm.trans himp
      have hq := congrArg (fun B => quad B stdNullVec stdNullVec) h0
      have hlin : quad ((8 * Real.pi * G) • improvedScalarStress M ξ φ 0) stdNullVec stdNullVec =
          (8 * Real.pi * G) * (quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec +
            ξ * quad (improvementTerm φ 0) stdNullVec stdNullVec) := by
        unfold quad improvedScalarStress
        simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
          smul_eq_mul]
      have hlin0 : quad ((8 * Real.pi * G) • canonicalScalarStress M φ 0) stdNullVec stdNullVec =
          (8 * Real.pi * G) * quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec := by
        unfold quad; simp [Matrix.smul_mulVec, dotProduct_smul]
      rw [hlin0, hlin, hT0, hI0] at hq
      have hprod : 8 * Real.pi * G * (ξ * -(8 * Real.pi ^ 2)) = 0 := by linarith
      have hne : 8 * Real.pi * G * (ξ * -(8 * Real.pi ^ 2)) ≠ 0 := by
        have h1 : 8 * Real.pi * G ≠ 0 := by positivity
        have h2 : -(8 * Real.pi ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
        exact mul_ne_zero h1 (mul_ne_zero hξ h2)
      exact hne hprod
  · refine ⟨fun a b => (contDiff_const.mul (hφ.pow 2)).contDiffOn.mul contDiffOn_const,
      fun x => by
        ext a b
        simp only [Matrix.transpose_apply, hconf, conformalPerturb, Matrix.smul_apply, smul_eq_mul]
        have hη : minkowskiMat (d := 4) b a = minkowskiMat (d := 4) a b := by
          fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]
        rw [hη],
      (hconf_props (0, 1) 0).1,
      by rw [(hconf_props (0, 1) 0).2.2]; exact hwald_ne,
      hconf_deriv,
      fun g s => by rw [(hconf_props g s).2.2, sub_self]⟩

theorem wald_entropy_shift_equivalence_reduction {M G ξ : ℝ} (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hconf_adm : AdmissiblePerturbation
      (conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)))
    (hint2 : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) :
    let h₀ := fun x => h x - conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2) x
    AdmissiblePerturbation h₀ ∧
    ((∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • improvedScalarStress M ξ φ x) ↔
      (∀ x, linEinsteinMatrix h₀ x = (8 * Real.pi * G) • canonicalScalarStress M φ x)) ∧
    ((∀ g s, entropyAccel M φ g s +
        (areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s) = 0) ↔
      (∀ g s, entropyAccel M φ g s + areaAccel h₀ g s / (4 * G) = 0)) ∧
    (∀ g s,
      Integrable (fun y : Fin 2 → ℝ =>
        pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g h (stdEdgeParam s y) 3 3) →
      Integrable (fun y : Fin 2 → ℝ => (φ (poincareEdgeParam g s y)) ^ 2) →
      firstOrderArea h g s / (4 * G) - waldCorrection ξ φ g s =
        firstOrderArea h₀ g s / (4 * G)) := by
  intro h₀
  set hconf := conformalPerturb (fun y => 8 * Real.pi * G * ξ * (φ y) ^ 2)
  have hh₀ : AdmissiblePerturbation h₀ := admissible_sub hh hconf_adm
  have hconf_props := conformalPerturb_area_and_accel (ξ := ξ) hG.ne' hφ
  have harea_sub : ∀ g s, areaAccel h g s / (4 * G) - waldCorrectionAccel ξ φ g s =
      areaAccel h₀ g s / (4 * G) := by
    intro g s
    rw [← (hconf_props g s).2.2]
    have hA_diff : areaAccel h₀ g s = areaAccel h g s - areaAccel hconf g s := by
      set h' := pullbackPerturbation g h
      have hh' : Smooth Set.univ h' := pullbackPerturbation_smooth g hh.smooth
      obtain ⟨C, hC⟩ := pullbackPerturbation_plane_deriv_decay hh g s
      have hstd_cd : ContDiff ℝ ∞ (stdEdgeParam s) := by
        rw [contDiff_pi]; intro i; fin_cases i
        · exact contDiff_const
        · exact contDiff_const
        · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
        · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
      have h2233 : ContDiff ℝ ∞ (fun z => h' z 2 2 + h' z 3 3) :=
        (contDiffOn_univ.mp (hh' 2 2)).add (contDiffOn_univ.mp (hh' 3 3))
      have hh_int : Integrable (fun y : Fin 2 → ℝ =>
          deriv (deriv (fun τ : ℝ =>
            h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s) := by
        have heq : (fun y : Fin 2 → ℝ =>
            deriv (deriv (fun τ : ℝ =>
              h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s) =
            fun y => nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) :=
          funext fun y => deriv_deriv_stdEdge h2233 y s
        rw [heq]
        have hnd1 : ContDiff ℝ ∞ (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) :=
          (contDiffOn_univ.mp (smooth_pd isOpen_univ h2233.contDiffOn 0)).add
            (contDiffOn_univ.mp (smooth_pd isOpen_univ h2233.contDiffOn 1))
        have hnd2 : ContDiff ℝ ∞ (nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3))) :=
          (contDiffOn_univ.mp (smooth_pd isOpen_univ hnd1.contDiffOn 0)).add
            (contDiffOn_univ.mp (smooth_pd isOpen_univ hnd1.contDiffOn 1))
        refine integrable_of_bound_inv_cube (hnd2.continuous.comp hstd_cd.continuous) (C := 8 * C) fun y => ?_
        have hfun : nullDeriv (fun z => h' z 2 2 + h' z 3 3) = fun z =>
            (pd 0 (fun w => h' w 2 2) z + pd 0 (fun w => h' w 3 3) z) +
            (pd 1 (fun w => h' w 2 2) z + pd 1 (fun w => h' w 3 3) z) := by
          ext z; unfold nullDeriv
          rw [pd_add (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 2 2)
            (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 3 3) 0,
            pd_add (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 2 2)
            (hh'.apply_differentiableAt isOpen_univ (mem_univ z) 3 3) 1]
        have hdp : ∀ c i, DifferentiableAt ℝ (pd c (fun w => h' w i i)) (stdEdgeParam s y) :=
          fun c i =>
            differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh' i i) c) (mem_univ _)
        have hexp : nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) =
            pd 0 (pd 0 (fun z => h' z 2 2)) (stdEdgeParam s y) +
            pd 0 (pd 0 (fun z => h' z 3 3)) (stdEdgeParam s y) +
            pd 0 (pd 1 (fun z => h' z 2 2)) (stdEdgeParam s y) +
            pd 0 (pd 1 (fun z => h' z 3 3)) (stdEdgeParam s y) +
            pd 1 (pd 0 (fun z => h' z 2 2)) (stdEdgeParam s y) +
            pd 1 (pd 0 (fun z => h' z 3 3)) (stdEdgeParam s y) +
            pd 1 (pd 1 (fun z => h' z 2 2)) (stdEdgeParam s y) +
            pd 1 (pd 1 (fun z => h' z 3 3)) (stdEdgeParam s y) := by
          have hnd_step : nullDeriv (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) =
              pd 0 (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) +
              pd 1 (nullDeriv (fun z => h' z 2 2 + h' z 3 3)) (stdEdgeParam s y) := rfl
          rw [hnd_step, hfun,
            pd_add ((hdp 0 2).fun_add (hdp 0 3)) ((hdp 1 2).fun_add (hdp 1 3)) 0,
            pd_add ((hdp 0 2).fun_add (hdp 0 3)) ((hdp 1 2).fun_add (hdp 1 3)) 1,
            pd_add (hdp 0 2) (hdp 0 3) 0, pd_add (hdp 1 2) (hdp 1 3) 0,
            pd_add (hdp 0 2) (hdp 0 3) 1, pd_add (hdp 1 2) (hdp 1 3) 1]
          ring
        rw [hexp]
        have b1 := (hC y 2 2 0 0).2; have b2 := (hC y 3 3 0 0).2
        have b3 := (hC y 2 2 0 1).2; have b4 := (hC y 3 3 0 1).2
        have b5 := (hC y 2 2 1 0).2; have b6 := (hC y 3 3 1 0).2
        have b7 := (hC y 2 2 1 1).2; have b8 := (hC y 3 3 1 1).2
        have h8 : 8 * C / (1 + ‖y‖) ^ 3 = 8 * (C / (1 + ‖y‖) ^ 3) := by ring
        rw [h8, abs_le]
        rw [abs_le] at b1 b2 b3 b4 b5 b6 b7 b8
        constructor <;> linarith
      have hc_int : Integrable (fun y : Fin 2 → ℝ =>
          deriv (deriv (fun τ : ℝ =>
            pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
              pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3)) s) := by
        have heq : (fun y : Fin 2 → ℝ =>
            deriv (deriv (fun τ : ℝ =>
              pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
                pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3)) s) =
            fun y => (16 * Real.pi * G * ξ) *
              deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s := by
          funext y
          have hinner : (fun τ : ℝ =>
              pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
                pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3) =
              fun τ => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g τ y)) ^ 2 := by
            funext τ
            rw [pullbackPerturbation_conformal]
            simp [conformalPerturb, minkowskiMat, minkowskiDiag, poincareEdgeParam]
            ring
          rw [hinner]
          have hd1 : deriv (fun τ : ℝ => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g τ y)) ^ 2) =
              fun τ => (16 * Real.pi * G * ξ) *
                deriv (fun u : ℝ => (φ (poincareEdgeParam g u y)) ^ 2) τ :=
            funext fun τ => deriv_const_mul_field _
          rw [hd1, deriv_const_mul_field]
        rw [heq]
        exact (hint2 g s).const_mul _
      have hpt : ∀ y : Fin 2 → ℝ,
          deriv (deriv (fun τ : ℝ =>
            pullbackPerturbation g h₀ (stdEdgeParam τ y) 2 2 +
              pullbackPerturbation g h₀ (stdEdgeParam τ y) 3 3)) s =
          deriv (deriv (fun τ : ℝ =>
            h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3)) s -
          deriv (deriv (fun τ : ℝ =>
            pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
              pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3)) s := by
        intro y
        have hγ : ContDiff ℝ ∞ (fun τ : ℝ => stdEdgeParam τ y) := by
          rw [contDiff_pi]; intro i; fin_cases i
          · exact contDiff_id
          · exact contDiff_id
          · exact contDiff_const
          · exact contDiff_const
        have hc2233 : ContDiff ℝ ∞ (fun z =>
            pullbackPerturbation g hconf z 2 2 + pullbackPerturbation g hconf z 3 3) :=
          (contDiffOn_univ.mp ((pullbackPerturbation_smooth g hconf_adm.smooth) 2 2)).add
            (contDiffOn_univ.mp ((pullbackPerturbation_smooth g hconf_adm.smooth) 3 3))
        have hf1 : ContDiff ℝ ∞ (fun τ : ℝ => h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3) :=
          h2233.comp hγ
        have hf2 : ContDiff ℝ ∞ (fun τ : ℝ =>
            pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
              pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3) :=
          hc2233.comp hγ
        have hsub : (fun τ : ℝ =>
            pullbackPerturbation g h₀ (stdEdgeParam τ y) 2 2 +
              pullbackPerturbation g h₀ (stdEdgeParam τ y) 3 3) =
            fun τ => (h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3) -
              (pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
                pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3) := by
          funext τ
          change (pullbackPerturbation g (fun z => h z - hconf z) (stdEdgeParam τ y)) 2 2 +
            (pullbackPerturbation g (fun z => h z - hconf z) (stdEdgeParam τ y)) 3 3 = _
          rw [pullbackPerturbation_sub]
          simp [h', Matrix.sub_apply]; ring
        rw [hsub]
        have hd1 : deriv (fun τ : ℝ =>
            (h' (stdEdgeParam τ y) 2 2 + h' (stdEdgeParam τ y) 3 3) -
              (pullbackPerturbation g hconf (stdEdgeParam τ y) 2 2 +
                pullbackPerturbation g hconf (stdEdgeParam τ y) 3 3)) =
            fun τ => deriv (fun u : ℝ => h' (stdEdgeParam u y) 2 2 + h' (stdEdgeParam u y) 3 3) τ -
              deriv (fun u : ℝ => pullbackPerturbation g hconf (stdEdgeParam u y) 2 2 +
                pullbackPerturbation g hconf (stdEdgeParam u y) 3 3) τ :=
          funext fun τ => deriv_sub (hf1.differentiable (by simp) τ) (hf2.differentiable (by simp) τ)
        rw [hd1]
        exact (((contDiff_deriv_infty hf1).differentiable (by simp) s).hasDerivAt.sub
          ((contDiff_deriv_infty hf2).differentiable (by simp) s).hasDerivAt).deriv
      unfold areaAccel
      simp_rw [hpt]
      rw [integral_sub hh_int hc_int]
      ring
    rw [hA_diff]
    ring
  refine ⟨hh₀, ?_, ?_, ?_⟩
  · constructor <;> intro heq x
    · rw [linEinsteinMatrix_sub hh.smooth hconf_adm.smooth x, heq x, (hconf_props (0, 1) 0).1 x]
      unfold improvedScalarStress
      rw [smul_add, add_sub_cancel_right]
    · have hsub := linEinsteinMatrix_sub hh.smooth hconf_adm.smooth x
      rw [heq x, (hconf_props (0, 1) 0).1 x] at hsub
      unfold improvedScalarStress
      rw [smul_add]
      exact eq_add_of_sub_eq hsub.symm
  · constructor <;> intro hall g s
    · rw [← harea_sub g s]; exact hall g s
    · rw [harea_sub g s]; exact hall g s
  · intro g s hinth hintφ
    rw [← (hconf_props g s).2.1]
    have hpt : ∀ y : Fin 2 → ℝ,
        pullbackPerturbation g h₀ (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g h₀ (stdEdgeParam s y) 3 3 =
        (pullbackPerturbation g h (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g h (stdEdgeParam s y) 3 3) -
        (pullbackPerturbation g hconf (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g hconf (stdEdgeParam s y) 3 3) := by
      intro y
      change (pullbackPerturbation g (fun z => h z - hconf z) (stdEdgeParam s y)) 2 2 +
          (pullbackPerturbation g (fun z => h z - hconf z) (stdEdgeParam s y)) 3 3 = _
      rw [pullbackPerturbation_sub]
      simp [Matrix.sub_apply]; ring
    have hint_conf : Integrable (fun y : Fin 2 → ℝ =>
        pullbackPerturbation g hconf (stdEdgeParam s y) 2 2 +
          pullbackPerturbation g hconf (stdEdgeParam s y) 3 3) := by
      have heq : (fun y : Fin 2 → ℝ =>
          pullbackPerturbation g hconf (stdEdgeParam s y) 2 2 +
            pullbackPerturbation g hconf (stdEdgeParam s y) 3 3) =
          fun y => (16 * Real.pi * G * ξ) * (φ (poincareEdgeParam g s y)) ^ 2 := by
        funext y
        rw [pullbackPerturbation_conformal]
        simp [conformalPerturb, minkowskiMat, minkowskiDiag, poincareEdgeParam]
        ring
      rw [heq]
      exact hintφ.const_mul _
    have hA_diff : firstOrderArea h₀ g s = firstOrderArea h g s - firstOrderArea hconf g s := by
      unfold firstOrderArea
      simp_rw [hpt]
      rw [integral_sub hinth hint_conf]
      ring
    rw [hA_diff]
    ring

theorem wald_entropy_shift_witness :
    ∃ (φ : (Fin 4 → ℝ) → ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      ContDiff ℝ ∞ φ ∧
      AdmissiblePerturbation h ∧
      AdmissiblePerturbation
        (conformalPerturb (fun y => 8 * Real.pi * 1 * (1 / 6) * (φ y) ^ 2)) ∧
      (∀ g s, Integrable (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s)) ∧
      φ 0 ≠ 0 ∧ h 0 ≠ 0 := by
  let b : ContDiffBump (0 : Position) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : (Fin 4 → ℝ) → ℝ := fun x => b (WithLp.toLp 2 x)
  let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := conformalPerturb (fun y => (φ y) ^ 2)
  have htoLp : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (WithLp.toLp 2 x : Position)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.comp htoLp
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 4 → ℝ) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hnorm : 2 ≤ ‖(WithLp.toLp 2 x : Position)‖ := by
      have hle : ‖x‖ ≤ ‖(WithLp.toLp 2 x : Position)‖ := norm_le_toLp2 x
      linarith
    exact hx (b.zero_of_le_dist (by simpa [b, dist_zero_right] using hnorm))
  have hφ0 : φ 0 = 1 := by
    have hz : (WithLp.toLp 2 (0 : Fin 4 → ℝ) : Position) = 0 := rfl
    change b (WithLp.toLp 2 (0 : Fin 4 → ℝ)) = 1
    rw [hz]
    exact b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])
  have hh_adm : AdmissiblePerturbation h := by
    refine admissible_of_compactSupport
      (fun a c => (hφ.pow 2).contDiffOn.mul contDiffOn_const)
      (fun x => by
        ext a c
        simp only [Matrix.transpose_apply, h, conformalPerturb, Matrix.smul_apply, smul_eq_mul]
        have hη : minkowskiMat (d := 4) c a = minkowskiMat (d := 4) a c := by
          fin_cases a <;> fin_cases c <;> simp [minkowskiMat, minkowskiDiag]
        rw [hη]) ?_
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport φ
    rw [Function.mem_support]
    intro h0
    apply hx
    ext a c
    simp [h, conformalPerturb, h0]
  have hconf_adm : AdmissiblePerturbation
      (conformalPerturb (fun y => 8 * Real.pi * 1 * (1 / 6) * (φ y) ^ 2)) := by
    have heq : conformalPerturb (fun y => 8 * Real.pi * 1 * (1 / 6) * (φ y) ^ 2) =
        fun y => (8 * Real.pi * 1 * (1 / 6)) • h y := by
      ext y a c; simp [h, conformalPerturb, mul_assoc]
    rw [heq]
    exact admissible_smul _ hh_adm
  have hint2 : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s) := by
    intro g s
    have hpe_cont : Continuous (poincareEdgeParam g s) := by
      unfold poincareEdgeParam lorentzAction
      refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
        continuous_const
      refine continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    have heq : (fun y : Fin 2 → ℝ =>
        deriv (deriv (fun τ : ℝ => (φ (poincareEdgeParam g τ y)) ^ 2)) s) =
        fun y => ∑ a : Fin 4, ∑ c : Fin 4,
          poincareNullDir g a * poincareNullDir g c *
            pd a (pd c (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y) :=
      funext fun y => deriv_deriv_poincareEdge (hφ.pow 2) g y s
    rw [heq]
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        ∑ a : Fin 4, ∑ c : Fin 4,
          poincareNullDir g a * poincareNullDir g c *
            pd a (pd c (fun z => (φ z) ^ 2)) (poincareEdgeParam g s y)) :=
      cont_sum Finset.univ fun a _ =>
        cont_sum Finset.univ fun c _ =>
          continuous_const.mul
            ((contDiffOn_univ.mp
              (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hφ.pow 2).contDiffOn c) a)).continuous.comp
              hpe_cont)
    have hφ2_supp : HasCompactSupport (fun z => (φ z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun z hz =>
        subset_tsupport φ (by rw [Function.mem_support] at hz ⊢; exact fun h0 => hz (by simp [h0]))
    have hcs_sum : HasCompactSupport (fun z =>
        ∑ a : Fin 4, ∑ c : Fin 4,
          poincareNullDir g a * poincareNullDir g c * pd a (pd c (fun w => (φ w) ^ 2)) z) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ2_supp.isCompact ?_
      intro z hz
      by_contra hnot
      have hopen : IsOpen (tsupport (fun w => (φ w) ^ 2))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have h0 : ∀ w ∈ (tsupport (fun u => (φ u) ^ 2))ᶜ, (φ w) ^ 2 = 0 :=
        fun w hw => image_eq_zero_of_notMem_tsupport (f := fun u => (φ u) ^ 2) hw
      have hpd20 : ∀ a c : Fin 4, pd a (pd c (fun w => (φ w) ^ 2)) z = 0 := fun a c => by
        have h1 : pd c (fun w => (φ w) ^ 2) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hnot] with w hw
          rw [pd_congr hopen h0 hw c, pd_const]
        rw [pd, h1.fderiv_eq]; exact pd_const 0 a
      rw [Function.mem_support] at hz
      exact hz (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => by
        rw [hpd20 a c, mul_zero])
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_comp_poincareEdge hcs_sum g s)
  have hh0 : h 0 ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    simp [h, conformalPerturb, hφ0, minkowskiMat, minkowskiDiag] at h00
  exact ⟨φ, h, hφ, hh_adm, hconf_adm, hint2, by rw [hφ0]; exact one_ne_zero, hh0⟩

end ImprovedStressTensorAndWaldShift

section PureGaugeControl

theorem linRiemann_pureGaugePerturb_eq_zero
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (x : Fin 4 → ℝ) :
    (pureGaugePerturb ξ x)ᵀ = pureGaugePerturb ξ x ∧
    (∀ a b c d : Fin 4, linRiemann (pureGaugePerturb ξ) a b c d x = 0) ∧
    (∀ b d : Fin 4, linRicci (pureGaugePerturb ξ) b d x = 0) ∧
    linScalarCurvature (pureGaugePerturb ξ) x = 0 ∧
    linEinsteinMatrix (pureGaugePerturb ξ) x = 0 := by
  have hh : Smooth Set.univ (pureGaugePerturb ξ) := fun a b =>
    (smooth_pd isOpen_univ (hξ b).contDiffOn a).add (smooth_pd isOpen_univ (hξ a).contDiffOn b)
  have hsymm : (pureGaugePerturb ξ x)ᵀ = pureGaugePerturb ξ x := by
    ext a b
    simp only [Matrix.transpose_apply, pureGaugePerturb, Matrix.of_apply]
    ring
  have hpd2 : ∀ u v i j : Fin 4,
      pd u (pd v (fun y => pureGaugePerturb ξ y i j)) x =
        pd u (pd v (pd i (fun y => ξ y j))) x + pd u (pd v (pd j (fun y => ξ y i))) x := by
    intro u v i j
    have h1 : pd v (fun y => pureGaugePerturb ξ y i j) =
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
  have hriem : ∀ a b c d : Fin 4, linRiemann (pureGaugePerturb ξ) a b c d x = 0 := by
    intro a b c d
    rw [linRiemann_formula isOpen_univ hh (mem_univ x) a b c d,
      hpd2 c b d a, hpd2 c a d b, hpd2 d b c a, hpd2 d a c b]
    have e1 := hpd3_comm c b d a
    have e2 := hpd3_comm c a d b
    have e3 : pd c (pd b (pd a (fun y => ξ y d))) x = pd c (pd a (pd b (fun y => ξ y d))) x := by
      have h : pd b (pd a (fun y => ξ y d)) = pd a (pd b (fun y => ξ y d)) :=
        funext fun y => pd_comm isOpen_univ (hξ d).contDiffOn (mem_univ y) b a
      rw [h]
    have e4 : pd d (pd b (pd a (fun y => ξ y c))) x = pd d (pd a (pd b (fun y => ξ y c))) x := by
      have h : pd b (pd a (fun y => ξ y c)) = pd a (pd b (fun y => ξ y c)) :=
        funext fun y => pd_comm isOpen_univ (hξ c).contDiffOn (mem_univ y) b a
      rw [h]
    rw [e1, e2, e3, e4]
    ring
  have hric : ∀ b d : Fin 4, linRicci (pureGaugePerturb ξ) b d x = 0 := fun b d => by
    unfold linRicci
    exact Finset.sum_eq_zero fun a _ => hriem a b a d
  have hscal : linScalarCurvature (pureGaugePerturb ξ) x = 0 := by
    unfold linScalarCurvature
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by rw [hric b d, mul_zero]
  have hein : linEinsteinMatrix (pureGaugePerturb ξ) x = 0 := by
    ext b d
    simp [linEinsteinMatrix, linEinstein, hric b d, hscal]
  exact ⟨hsymm, hriem, hric, hscal, hein⟩

theorem pureGaugePerturb_zero_both_sides {M G : ℝ} (hG : 0 < G)
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hadm : AdmissiblePerturbation (pureGaugePerturb ξ)) :
    (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x = 0) ∧
    (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x =
      (8 * Real.pi * G) • canonicalScalarStress M 0 x) ∧
    (∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0) ∧
    (∀ g s, entropyAccel M 0 g s + areaAccel (pureGaugePerturb ξ) g s / (4 * G) = 0) ∧
    (∀ h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ, AdmissiblePerturbation h →
      AdmissiblePerturbation (fun x => h x + pureGaugePerturb ξ x) ∧
      (∀ x, linEinsteinMatrix (fun y => h y + pureGaugePerturb ξ y) x =
        linEinsteinMatrix h x) ∧
      (∀ g s, areaAccel (fun y => h y + pureGaugePerturb ξ y) g s = areaAccel h g s)) := by
  have hT0 : ∀ x, canonicalScalarStress M 0 x = 0 := fun x => by
    ext a b
    have hpd0 : ∀ c : Fin 4, pd c (0 : (Fin 4 → ℝ) → ℝ) x = 0 := fun c => pd_const 0 c
    simp [canonicalScalarStress, scalarStressEnergy, scalarKinetic, hpd0]
  have hE0 : ∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x = 0 := fun x =>
    (linRiemann_pureGaugePerturb_eq_zero hξ x).2.2.2.2
  have hR0 : ∀ x, linRicciMatrix (pureGaugePerturb ξ) x = 0 := fun x => by
    ext b d; exact (linRiemann_pureGaugePerturb_eq_zero hξ x).2.2.1 b d
  have hA0 : ∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0 := fun g s => by
    have h := integral_linRicci_poincare_eq_neg_areaAccel hadm g s
    simp_rw [hR0] at h
    have hz : (fun y : Fin 2 → ℝ =>
        quad (0 : Matrix (Fin 4) (Fin 4) ℝ) (poincareNullDir g) (poincareNullDir g)) =
        fun _ => 0 := funext fun _ => by simp [quad]
    rw [hz, integral_zero] at h
    linarith
  have hS0 : ∀ g s, entropyAccel M 0 g s = 0 := fun g s => by
    unfold entropyAccel
    simp_rw [hT0]
    have hz : (fun y : Fin 2 → ℝ =>
        quad (0 : Matrix (Fin 4) (Fin 4) ℝ) (poincareNullDir g) (poincareNullDir g)) =
        fun _ => 0 := funext fun _ => by simp [quad]
    rw [hz, integral_zero, mul_zero]
  have h4G : (4 * G) ≠ 0 := mul_ne_zero (by norm_num) hG.ne'
  refine ⟨hE0, fun x => by rw [hE0 x, hT0 x, smul_zero], hA0,
    fun g s => by rw [hS0 g s, hA0 g s, zero_add, div_eq_iff h4G, zero_mul], fun h hh => ?_⟩
  have hsum_adm : AdmissiblePerturbation (fun x => h x + pureGaugePerturb ξ x) :=
    admissible_add hh hadm
  refine ⟨hsum_adm, fun x => by
    rw [linEinsteinMatrix_add hh.smooth hadm.smooth x, hE0 x, add_zero], fun g s => ?_⟩
  have h1 := integral_linRicci_poincare_eq_neg_areaAccel hsum_adm g s
  have h2 := integral_linRicci_poincare_eq_neg_areaAccel hh g s
  have hric_eq : ∀ y : Fin 2 → ℝ,
      linRicciMatrix (fun z => h z + pureGaugePerturb ξ z) (poincareEdgeParam g s y) =
        linRicciMatrix h (poincareEdgeParam g s y) := fun y => by
    ext a b
    simp only [linRicciMatrix, Matrix.of_apply, linRicci_add hh.smooth hadm.smooth,
      (linRiemann_pureGaugePerturb_eq_zero hξ _).2.2.1 a b, add_zero]
  simp_rw [hric_eq] at h1
  linarith

theorem pureGaugePerturb_compactSupport_firstOrderArea_zero
    {ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) :
    AdmissiblePerturbation (pureGaugePerturb ξ) ∧
    (∀ g s, firstOrderArea (pureGaugePerturb ξ) g s = 0) ∧
    (∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0) := by
  have hh : Smooth Set.univ (pureGaugePerturb ξ) := fun a b =>
    (smooth_pd isOpen_univ (hξ b).contDiffOn a).add (smooth_pd isOpen_univ (hξ a).contDiffOn b)
  have hsymm : ∀ x, (pureGaugePerturb ξ x)ᵀ = pureGaugePerturb ξ x := fun x =>
    (linRiemann_pureGaugePerturb_eq_zero hξ x).1
  have hpg_supp : HasCompactSupport (pureGaugePerturb ξ) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport ξ)ᶜ := (isClosed_tsupport ξ).isOpen_compl
    have h0 : ∀ y ∈ (tsupport ξ)ᶜ, ∀ a, ξ y a = 0 := fun y hy a => by
      have : ξ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [this]; rfl
    have hpg0 : pureGaugePerturb ξ x = 0 := by
      ext a b
      simp only [pureGaugePerturb, Matrix.of_apply, Matrix.zero_apply]
      rw [pd_congr hopen (fun y hy => h0 y hy b) hnot a,
        pd_congr hopen (fun y hy => h0 y hy a) hnot b, pd_const, pd_const, add_zero]
    rw [Function.mem_support] at hx
    exact hx hpg0
  have hadm : AdmissiblePerturbation (pureGaugePerturb ξ) :=
    admissible_of_compactSupport hh hsymm hpg_supp
  have hA0 : ∀ g s, areaAccel (pureGaugePerturb ξ) g s = 0 :=
    (pureGaugePerturb_zero_both_sides (M := 0) (G := 1) one_pos hξ hadm).2.2.1
  refine ⟨hadm, fun g s => ?_, hA0⟩
  set Λ := (sl2c_to_lorentz g.2).val
  let ξ' : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => Λᵀ *ᵥ ξ (lorentzAction (sl2c_to_lorentz g.2) x + g.1)
  have haff_cd : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => lorentzAction (sl2c_to_lorentz g.2) x + g.1) :=
    Λ.mulVecLin.toContinuousLinearMap.contDiff.add contDiff_const
  have hξ'_cd : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ' x a) := fun a => by
    have heq : (fun x => ξ' x a) = fun x => ∑ p : Fin 4, Λ p a * ξ (Λ *ᵥ x + g.1) p := by
      ext x; simp [ξ', lorentzAction, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rfl
    rw [heq]
    exact ContDiff.sum fun p _ => contDiff_const.mul ((hξ p).comp haff_cd)
  have hpb_eq : ∀ x, pullbackPerturbation g (pureGaugePerturb ξ) x = pureGaugePerturb ξ' x := by
    intro x
    ext a b
    have hpd_ξ' : ∀ u v : Fin 4,
        pd u (fun y => ξ' y v) x =
          ∑ p : Fin 4, ∑ q : Fin 4, Λ p v * Λ q u * pd q (fun y => ξ y p) (Λ *ᵥ x + g.1) := by
      intro u v
      have heq : (fun y => ξ' y v) = fun y => ∑ p : Fin 4, Λ p v * ξ (Λ *ᵥ y + g.1) p := by
        ext y; simp [ξ', lorentzAction, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rfl
      have hdp0 : ∀ p : Fin 4, DifferentiableAt ℝ (fun y => ξ (Λ *ᵥ y + g.1) p) x := fun p =>
        ((hξ p).comp haff_cd).differentiable (by simp) x
      have hdp : ∀ p : Fin 4, DifferentiableAt ℝ (fun y => Λ p v * ξ (Λ *ᵥ y + g.1) p) x := fun p =>
        (hdp0 p).const_mul (Λ p v)
      rw [heq, pd_sum Finset.univ fun p _ => hdp p]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pd_const_mul (Λ p v) (hdp0 p), pd_linear_affine (hξ p) Λ g.1 x u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    simp only [pullbackPerturbation, pureGaugePerturb, lorentzAction, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, hpd_ξ', Finset.sum_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    have h1 : ∑ q : Fin 4, ∑ p : Fin 4,
          Λ p a * pd p (fun y => ξ y q) (Λ *ᵥ x + g.1) * Λ q b =
        ∑ p : Fin 4, ∑ q : Fin 4, Λ p b * Λ q a * pd q (fun y => ξ y p) (Λ *ᵥ x + g.1) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have h2 : ∑ q : Fin 4, ∑ p : Fin 4,
          Λ p a * pd q (fun y => ξ y p) (Λ *ᵥ x + g.1) * Λ q b =
        ∑ p : Fin 4, ∑ q : Fin 4, Λ p a * Λ q b * pd q (fun y => ξ y p) (Λ *ᵥ x + g.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h1, h2]
  have hstd_cd : ContDiff ℝ ∞ (stdEdgeParam s) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
  let V2 : (Fin 2 → ℝ) → ℝ := fun y => ξ' (stdEdgeParam s y) 2
  let V3 : (Fin 2 → ℝ) → ℝ := fun y => ξ' (stdEdgeParam s y) 3
  have hV2_cd : ContDiff ℝ ∞ V2 := (hξ'_cd 2).comp hstd_cd
  have hV3_cd : ContDiff ℝ ∞ V3 := (hξ'_cd 3).comp hstd_cd
  have hξ'_supp : ∀ a : Fin 4, HasCompactSupport (fun y : Fin 2 → ℝ => ξ' (stdEdgeParam s y) a) := by
    intro a
    have hcomp : HasCompactSupport (fun x => ∑ p : Fin 4, Λ p a * ξ x p) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
      intro x hx
      by_contra hnot
      have hx0 : ξ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [Function.mem_support] at hx
      exact hx (Finset.sum_eq_zero fun p _ => by rw [hx0]; simp)
    have heq : (fun y : Fin 2 → ℝ => ξ' (stdEdgeParam s y) a) =
        fun y => (fun x => ∑ p : Fin 4, Λ p a * ξ x p) (poincareEdgeParam g s y) := by
      funext y; simp [ξ', poincareEdgeParam, lorentzAction, Matrix.mulVec, dotProduct]
    rw [heq]
    exact hasCompactSupport_comp_poincareEdge hcomp g s
  have hV2_deriv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ V2 y (Pi.single 0 1) = pd 2 (fun z => ξ' z 2) (stdEdgeParam s y) := by
    intro y
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun i => match i with
        | 0 => 0
        | 1 => 0
        | 2 => ContinuousLinearMap.proj 0
        | 3 => ContinuousLinearMap.proj 1
    have hγ : HasFDerivAt (stdEdgeParam s) L y := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hasFDerivAt_const s y
      · exact hasFDerivAt_const s y
      · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt V2 ((fderiv ℝ (fun z => ξ' z 2) (stdEdgeParam s y)).comp L) y :=
      (((hξ'_cd 2).differentiable (by simp) (stdEdgeParam s y)).hasFDerivAt).comp y hγ
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, pd]
    congr 1; ext i; fin_cases i <;> simp [L]
  have hV3_deriv : ∀ y : Fin 2 → ℝ,
      fderiv ℝ V3 y (Pi.single 1 1) = pd 3 (fun z => ξ' z 3) (stdEdgeParam s y) := by
    intro y
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ContinuousLinearMap.pi fun i => match i with
        | 0 => 0
        | 1 => 0
        | 2 => ContinuousLinearMap.proj 0
        | 3 => ContinuousLinearMap.proj 1
    have hγ : HasFDerivAt (stdEdgeParam s) L y := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact hasFDerivAt_const s y
      · exact hasFDerivAt_const s y
      · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt V3 ((fderiv ℝ (fun z => ξ' z 3) (stdEdgeParam s y)).comp L) y :=
      (((hξ'_cd 3).differentiable (by simp) (stdEdgeParam s y)).hasFDerivAt).comp y hγ
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, pd]
    congr 1; ext i; fin_cases i <;> simp [L]
  have hI2_int : Integrable (fun y : Fin 2 → ℝ => fderiv ℝ V2 y (Pi.single 0 1)) :=
    ((hV2_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      (((hξ'_supp 2).fderiv ℝ).comp_left (g := fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) rfl)
  have hI3_int : Integrable (fun y : Fin 2 → ℝ => fderiv ℝ V3 y (Pi.single 1 1)) :=
    ((hV3_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
      (((hξ'_supp 3).fderiv ℝ).comp_left (g := fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L (Pi.single 1 1)) rfl)
  have hI2_zero : ∫ y : Fin 2 → ℝ, fderiv ℝ V2 y (Pi.single 0 1) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : Fin 2 → ℝ => (1 : ℝ)) (g := V2) (v := Pi.single 0 1) (μ := volume)
      (by simp)
      (by simpa using hI2_int)
      (by simpa using hV2_cd.continuous.integrable_of_hasCompactSupport (hξ'_supp 2))
      (fun _ _ => differentiableAt_const 1)
      (fun y _ => hV2_cd.differentiable (by simp) y)
    simpa [fderiv_const] using h
  have hI3_zero : ∫ y : Fin 2 → ℝ, fderiv ℝ V3 y (Pi.single 1 1) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : Fin 2 → ℝ => (1 : ℝ)) (g := V3) (v := Pi.single 1 1) (μ := volume)
      (by simp)
      (by simpa using hI3_int)
      (by simpa using hV3_cd.continuous.integrable_of_hasCompactSupport (hξ'_supp 3))
      (fun _ _ => differentiableAt_const 1)
      (fun y _ => hV3_cd.differentiable (by simp) y)
    simpa [fderiv_const] using h
  unfold firstOrderArea
  have heq : (fun y : Fin 2 → ℝ =>
      pullbackPerturbation g (pureGaugePerturb ξ) (stdEdgeParam s y) 2 2 +
        pullbackPerturbation g (pureGaugePerturb ξ) (stdEdgeParam s y) 3 3) =
      fun y => 2 * fderiv ℝ V2 y (Pi.single 0 1) + 2 * fderiv ℝ V3 y (Pi.single 1 1) := by
    funext y
    rw [hpb_eq, hV2_deriv y, hV3_deriv y]
    simp [pureGaugePerturb]; ring
  rw [heq, integral_add (hI2_int.const_mul 2) (hI3_int.const_mul 2),
    integral_const_mul, integral_const_mul, hI2_zero, hI3_zero]
  ring

theorem pureGaugePerturb_nonzero_witness :
    ∃ ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      pureGaugePerturb ξ 0 ≠ 0 ∧
      AdmissiblePerturbation (pureGaugePerturb ξ) ∧
      (∀ x, linEinsteinMatrix (pureGaugePerturb ξ) x = 0) ∧
      (∀ g s, firstOrderArea (pureGaugePerturb ξ) g s = 0 ∧
        areaAccel (pureGaugePerturb ξ) g s = 0) := by
  let b : ContDiffBump (0 : Position) := ⟨1, 2, by norm_num, by norm_num⟩
  let ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x a =>
    if a = 0 then x 0 * b (WithLp.toLp 2 x) else 0
  have htoLp : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => (WithLp.toLp 2 x : Position)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff
  have hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a) := fun a => by
    by_cases ha : a = 0
    · subst ha
      simpa [ξ] using (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul
        (b.contDiff.comp htoLp)
    · simpa [ξ, ha] using contDiff_const
  have hsupp : HasCompactSupport ξ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 4 → ℝ) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hnorm : 2 ≤ ‖(WithLp.toLp 2 x : Position)‖ := by
      have hle : ‖x‖ ≤ ‖(WithLp.toLp 2 x : Position)‖ := norm_le_toLp2 x
      linarith
    have hb0 : b (WithLp.toLp 2 x) = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hnorm)
    apply hx
    ext a
    by_cases ha : a = 0
    · subst ha; simp [ξ, hb0]
    · simp [ξ, ha]
  have hne : pureGaugePerturb ξ 0 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hball : ∀ y ∈ Metric.ball (0 : Fin 4 → ℝ) (1 / 2), ξ y 0 = y 0 := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hnorm : ‖(WithLp.toLp 2 y : Position)‖ ≤ 1 := by
        have hsq : ‖(WithLp.toLp 2 y : Position)‖ ^ 2 ≤ 1 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hc : ∀ i : Fin 4, ‖y i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i =>
            pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y i).trans hy.le) 2
          calc ∑ i : Fin 4, ‖(WithLp.toLp 2 y : Position) i‖ ^ 2
              ≤ ∑ _i : Fin 4, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hc i
            _ = 1 := by simp [Finset.sum_const]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 y : Position)]
      have hb1 : b (WithLp.toLp 2 y) = 1 :=
        b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, dist_zero_right] using hnorm)
      simp [ξ, hb1]
    have hpd0 : pd 0 (fun y => ξ y 0) 0 = 1 := by
      rw [pd_congr Metric.isOpen_ball hball (Metric.mem_ball_self (by norm_num)) 0]
      have hproj : HasFDerivAt (fun y : Fin 4 → ℝ => y 0)
          (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) 0 :=
        (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt
      rw [pd, hproj.fderiv]
      simp
    simp [pureGaugePerturb, hpd0] at h00
  obtain ⟨hadm, hA1, hA2⟩ := pureGaugePerturb_compactSupport_firstOrderArea_zero hξ hsupp
  exact ⟨ξ, hξ, hsupp, hne, hadm,
    fun x => (linRiemann_pureGaugePerturb_eq_zero hξ x).2.2.2.2,
    fun g s => ⟨hA1 g s, hA2 g s⟩⟩

end PureGaugeControl

section GravitationalWaveVacuumControl

theorem hertzScalar_smooth_and_massless_wave :
    ContDiff ℝ ∞ hertzScalar ∧
    (∀ x : Fin 4 → ℝ, flatDalembertian hertzScalar x = 0) :=
  hertzScalar_smooth_and_wave_aux

theorem gravitational_wave_vacuum_zero_both_sides {m G : ℝ} (hG : 0 < G) :
    AdmissiblePerturbation localizedGW ∧
    (∀ x μ, lorenzDiv localizedGW μ x = 0) ∧
    (∀ x, metricTraceFlat localizedGW x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x = 0) ∧
    (∀ x, linEinsteinMatrix localizedGW x =
      (8 * Real.pi * G) • canonicalScalarStress (2 * Real.pi * m) 0 x) ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] = 448 / 243 ∧
    linRiemann localizedGW 1 0 2 0 ![0, 1, 0, 1] ≠ 0 ∧
    (∀ g s, areaAccel localizedGW g s = 0) ∧
    (∀ g s, entropyAccel (2 * Real.pi * m) 0 g s + areaAccel localizedGW g s / (4 * G) = 0) := by
  obtain ⟨hadm, hlor, htr, hein0, hriem, harea0⟩ := localizedGW_core_properties
  have hT0 : ∀ x, canonicalScalarStress (2 * Real.pi * m) 0 x = 0 := fun x => by
    ext a b
    have hpd0 : ∀ c : Fin 4, pd c (0 : (Fin 4 → ℝ) → ℝ) x = 0 := fun c => pd_const 0 c
    simp [canonicalScalarStress, scalarStressEnergy, scalarKinetic, hpd0]
  have hS0 : ∀ g s, entropyAccel (2 * Real.pi * m) 0 g s = 0 := fun g s => by
    unfold entropyAccel
    simp_rw [hT0]
    have hz : (fun _ : Fin 2 → ℝ =>
        quad (0 : Matrix (Fin 4) (Fin 4) ℝ) (poincareNullDir g) (poincareNullDir g)) =
        fun _ => 0 := funext fun _ => by simp [quad]
    rw [hz, integral_zero, mul_zero]
  have h4G : (4 * G) ≠ 0 := mul_ne_zero (by norm_num) hG.ne'
  refine ⟨hadm, hlor, htr, hein0,
    fun x => by rw [hein0 x, hT0 x, smul_zero],
    hriem, by rw [hriem]; norm_num, harea0,
    fun g s => by rw [hS0 g s, harea0 g s, zero_add, div_eq_iff h4G, zero_mul]⟩

theorem ttPlaneWave_aligned_and_decay_control :
    let hAligned := alignedTTPlaneWave Real.cos (fun _ => 0)
    let hStd := ttPlaneWave Real.cos (fun _ => 0)
    (∀ x, linEinsteinMatrix hAligned x = 0) ∧
    (∀ x, hAligned x 2 2 + hAligned x 3 3 = 0) ∧
    (∀ s, firstOrderArea hAligned (0, 1) s = 0 ∧ areaAccel hAligned (0, 1) s = 0) ∧
    linRiemann hAligned 2 0 2 0 0 ≠ 0 ∧
    (∀ x, linEinsteinMatrix hStd x = 0) ∧
    ¬ AdmissiblePerturbation hStd := by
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
  have hA_ein : ∀ x, linEinsteinMatrix hAligned x = 0 := fun x => by
    have hric : ∀ b d, linRicci hAligned b d x = 0 := fun b d => by
      rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ hA_smooth (fun y _ => hA_symm y)
        (mem_univ x) b d, hA_box b d x,
        show lorenzDiv hAligned d = fun _ => 0 from funext fun y => hA_lor y d,
        show lorenzDiv hAligned b = fun _ => 0 from funext fun y => hA_lor y b,
        pd_const, pd_const]
      ring
    ext b d
    simp [linEinsteinMatrix, linEinstein, linScalarCurvature, hric]
  have hA_2233 : ∀ x, hAligned x 2 2 + hAligned x 3 3 = 0 := fun x => by
    simp [hAligned, alignedTTPlaneWave, alignedPlusPol]
  have hA_area : ∀ s, firstOrderArea hAligned (0, 1) s = 0 ∧ areaAccel hAligned (0, 1) s = 0 := by
    intro s
    constructor
    · unfold firstOrderArea
      simp only [pullbackPerturbation_one, hA_2233, integral_zero, mul_zero]
    · unfold areaAccel
      simp only [pullbackPerturbation_one, hA_2233]
      have hd : deriv (deriv (fun _ : ℝ => (0 : ℝ))) s = 0 := by
        have h1 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
        rw [h1, deriv_const]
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
  have hStd_ein : ∀ x, linEinsteinMatrix hStd x = 0 := fun x => by
    ext b d
    have h1 := hasDerivAt_einsteinMatrix_perturbed isOpen_univ
      (smooth_ttPlaneWave (fPlus := Real.cos) (fCross := fun _ => 0) Real.contDiff_cos contDiff_const)
      (fun y _ => ttPlaneWave_symm Real.cos (fun _ => 0) y) (mem_univ x) b d
    have h2 := (ttPlaneWave_linearized_vacuum_einstein (fPlus := Real.cos) (fCross := fun _ => 0)
      Real.contDiff_cos contDiff_const x b d).2
    change linEinstein (ttPlaneWave Real.cos (fun _ => 0)) b d x = 0
    exact h1.unique h2
  have hStd_not_adm : ¬ AdmissiblePerturbation hStd := by
    intro hadm
    obtain ⟨C, hC⟩ := hadm.plane_deriv_decay (0, 1) 0
    let t : ℝ := max C 0 + 1
    let y : Fin 2 → ℝ := ![t, -(Real.pi / 2)]
    have hbound := (hC y 1 1 0 0).1
    have hpe : poincareEdgeParam (0, 1) 0 y = ![0, 0, t, -(Real.pi / 2)] := by
      ext i; fin_cases i <;> simp [poincareEdgeParam, stdEdgeParam, lorentzAction, y]
    have h11 : (fun z => hStd z 1 1) = fun z => Real.cos (1 * z 0 - z 3) := by
      ext z; simp [hStd, ttPlaneWave, plusPol, crossPol]
    rw [hpe, h11, pd_wavePhase 1 Real.contDiff_cos 0] at hbound
    simp only [↓reduceIte, one_mul, Matrix.cons_val_zero, Matrix.cons_val,
      mul_zero, zero_sub, neg_neg, Real.deriv_cos, Real.sin_pi_div_two, abs_neg, abs_one] at hbound
    have hy_ge : t ≤ ‖y‖ := by
      have ht_nn : 0 ≤ t := by dsimp [t]; positivity
      have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
      simpa [y, abs_of_nonneg ht_nn] using h0
    have hden_gt : C < (1 + ‖y‖) ^ 2 := by
      have h1 : max C 0 + 2 ≤ 1 + ‖y‖ := by dsimp [t] at hy_ge; linarith
      have h2 : max C 0 + 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [le_max_right C 0]
      linarith [le_max_left C 0]
    have hlt : C / (1 + ‖y‖) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hden_gt
    linarith
  exact ⟨hA_ein, hA_2233, hA_area, hA_riem, hStd_ein, hStd_not_adm⟩

end GravitationalWaveVacuumControl

section WrongCouplingControl

private def sl2cRot1 : SL2C :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by simp [Matrix.det_fin_two]⟩

private def sl2cRot2 : SL2C :=
  ⟨!![((1 - Complex.I) / Real.sqrt 2 : ℂ), 0; 0, ((1 + Complex.I) / Real.sqrt 2 : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hne]
    rw [hs]
    ring_nf
    simp [Complex.I_sq]
    norm_num⟩

private def sl2cRot3 : SL2C :=
  ⟨!![((1 + Complex.I) / Real.sqrt 2 : ℂ), 0; 0, ((1 - Complex.I) / Real.sqrt 2 : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hne]
    rw [hs]
    ring_nf
    simp [Complex.I_sq]
    norm_num⟩

private def sl2cRot4 : SL2C :=
  ⟨!![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ);
      ((-1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    field_simp [hne]
    rw [hs]
    ring⟩

private def sl2cRot5 : SL2C :=
  ⟨!![((1 / Real.sqrt 2 : ℝ) : ℂ), ((-1 / Real.sqrt 2 : ℝ) : ℂ);
      ((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    push_cast
    field_simp [hne]
    rw [hs]
    ring⟩

private theorem poincareNullDir_eval (x : Fin 4 → ℝ) (A : SL2C) :
    poincareNullDir (x, A) =
      fromHermitian2 (sl2cAct A !![1, 1; 1, 1]) := by
  have heq : (sl2c_to_lorentz A).val *ᵥ stdNullVec =
      fun μ => fromHermitian2 (sl2cAct A (toHermitian2 (fun j => if j = 0 then 1 else 0))) μ +
        fromHermitian2 (sl2cAct A (toHermitian2 (fun j => if j = 1 then 1 else 0))) μ := by
    change sl2cToLorentzMatrix A *ᵥ stdNullVec = _
    ext ν
    simp [stdNullVec, sl2cToLorentzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change (sl2c_to_lorentz A).val *ᵥ stdNullVec = _
  rw [heq]
  have hsum : sl2cAct A (toHermitian2 (fun j => if j = 0 then 1 else 0)) +
      sl2cAct A (toHermitian2 (fun j => if j = 1 then 1 else 0)) =
      sl2cAct A !![1, 1; 1, 1] := by
    unfold sl2cAct
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [toHermitian2]
  ext ν
  rw [← hsum]
  fin_cases ν <;> simp [fromHermitian2] <;> ring

private theorem poincareNullDir_six_dirs (x : Fin 4 → ℝ) :
    poincareNullDir (x, 1) = ![1, 1, 0, 0] ∧
    poincareNullDir (x, sl2cRot1) = ![1, -1, 0, 0] ∧
    poincareNullDir (x, sl2cRot2) = ![1, 0, 1, 0] ∧
    poincareNullDir (x, sl2cRot3) = ![1, 0, -1, 0] ∧
    poincareNullDir (x, sl2cRot4) = ![1, 0, 0, 1] ∧
    poincareNullDir (x, sl2cRot5) = ![1, 0, 0, -1] := by
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
  have hne2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hne2c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [poincareNullDir, lorentzAction, stdNullVec]
  · rw [poincareNullDir_eval]
    have hmat : sl2cAct sl2cRot1 !![1, 1; 1, 1] = !![1, -1; -1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2cAct, sl2cRot1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hmat]
    ext μ; fin_cases μ <;> simp [fromHermitian2]; norm_num
  · rw [poincareNullDir_eval]
    have hmat : sl2cAct sl2cRot2 !![1, 1; 1, 1] = !![1, -Complex.I; Complex.I, 1] := by
      ext i j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [sl2cAct, sl2cRot2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
            map_div₀, map_sub, map_add, map_one, map_zero, Complex.conj_I, Complex.conj_ofReal,
            mul_zero, zero_mul, add_zero, zero_add, mul_one]
         field_simp [hne2c]; ring_nf; simp only [hsq2c, Complex.I_sq]; ring)
    rw [hmat]
    ext μ; fin_cases μ <;> simp [fromHermitian2]; norm_num
  · rw [poincareNullDir_eval]
    have hmat : sl2cAct sl2cRot3 !![1, 1; 1, 1] = !![1, Complex.I; -Complex.I, 1] := by
      ext i j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [sl2cAct, sl2cRot3, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
            map_div₀, map_sub, map_add, map_one, map_zero, Complex.conj_I, Complex.conj_ofReal,
            mul_zero, zero_mul, add_zero, zero_add, mul_one]
         field_simp [hne2c]; ring_nf; simp only [hsq2c, Complex.I_sq]; ring)
    rw [hmat]
    ext μ; fin_cases μ <;> simp [fromHermitian2]; norm_num
  · rw [poincareNullDir_eval]
    have hmat : sl2cAct sl2cRot4 !![1, 1; 1, 1] = !![2, 0; 0, 0] := by
      ext i j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [sl2cAct, sl2cRot4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.star_def, Complex.conj_ofReal, mul_one]
         push_cast; field_simp [hne2c]; rw [hsq2c]; ring)
    rw [hmat]
    ext μ; fin_cases μ <;> simp [fromHermitian2]
  · rw [poincareNullDir_eval]
    have hmat : sl2cAct sl2cRot5 !![1, 1; 1, 1] = !![0, 0; 0, 2] := by
      ext i j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (simp only [sl2cAct, sl2cRot5, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.star_def, Complex.conj_ofReal, mul_one]
         push_cast; field_simp [hne2c]; rw [hsq2c]; ring)
    rw [hmat]
    ext μ; fin_cases μ <;> simp [fromHermitian2]

theorem wrong_coupling_breaks_statement_one {M G c : ℝ}
    (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (hTne : ∃ x₀ : Fin 4 → ℝ, canonicalScalarStress M φ x₀ ≠ 0)
    (hint : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (heq : ∀ x, linEinsteinMatrix h x = c • canonicalScalarStress M φ x) :
    ∃ (g : PoincareCover) (s : ℝ),
      entropyAccel M φ g s + areaAccel h g s / (4 * G) ≠ 0 := by
  have hex_pd : ∃ (x₁ : Fin 4 → ℝ) (a : Fin 4), pd a φ x₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x₀, hx₀⟩ := hTne
    have hbox0 : flatDalembertian φ x₀ = 0 := by
      unfold flatDalembertian
      refine Finset.sum_eq_zero fun a _ => ?_
      have ha0 : pd a φ = fun _ => 0 := funext fun y => hall y a
      rw [ha0, pd_const, mul_zero]
    have hMφ0 : M ^ 2 * φ x₀ = 0 := by linarith [heom x₀]
    have hT0 : canonicalScalarStress M φ x₀ = 0 := by
      ext a b
      have hkin0 : scalarKinetic (fun _ => minkowskiMat) φ x₀ = 0 := by
        unfold scalarKinetic
        have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
            (minkowskiMat (d := 4))⁻¹ i j * (pd i φ x₀ * pd j φ x₀) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            rw [hall x₀ i, hall x₀ j]; ring
        rw [hsum, mul_zero]
      have hpot0 : M ^ 2 * φ x₀ ^ 2 / 2 = 0 := by
        have : M ^ 2 * φ x₀ ^ 2 = (M ^ 2 * φ x₀) * φ x₀ := by ring
        rw [this, hMφ0, zero_mul, zero_div]
      simp [canonicalScalarStress, scalarStressEnergy, hall x₀, hkin0, hpot0]
    exact hx₀ hT0
  obtain ⟨x₁, a₁, ha₁⟩ := hex_pd
  have hex_A : ∃ A : SL2C,
      ∑ a : Fin 4, poincareNullDir (x₁, A) a * pd a φ x₁ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := poincareNullDir_six_dirs x₁
    have e0 := hnone 1; rw [d0] at e0
    have e1 := hnone sl2cRot1; rw [d1] at e1
    have e2 := hnone sl2cRot2; rw [d2] at e2
    have e3 := hnone sl2cRot3; rw [d3] at e3
    have e4 := hnone sl2cRot4; rw [d4] at e4
    have e5 := hnone sl2cRot5; rw [d5] at e5
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, neg_mul, zero_mul, add_zero] at e0 e1 e2 e3 e4 e5
    have ha_cases : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by fin_cases a₁ <;> simp
    rcases ha_cases with rfl | rfl | rfl | rfl <;> apply ha₁ <;> linarith
  obtain ⟨A, hA⟩ := hex_A
  refine ⟨(x₁, A), 0, ?_⟩
  set g : PoincareCover := (x₁, A)
  have harea : areaAccel h g 0 =
      -c * ∫ y : Fin 2 → ℝ,
        quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) := by
    have h1 := integral_linRicci_poincare_eq_neg_areaAccel hh g 0
    have hpt : ∀ y : Fin 2 → ℝ,
        quad (linRicciMatrix h (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) =
        c * quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) := fun y => by
      rw [← quad_linEinstein_eq_linRicci_null h _ _ (quad_minkowskiMat_poincareNullDir g), heq]
      simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    simp_rw [hpt] at h1
    rw [integral_const_mul] at h1
    linarith
  have hcomb : entropyAccel M φ g 0 + areaAccel h g 0 / (4 * G) =
      ((8 * Real.pi * G - c) / (4 * G)) *
        ∫ y : Fin 2 → ℝ,
          quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
            (poincareNullDir g) (poincareNullDir g) := by
    rw [harea]
    unfold entropyAccel
    field_simp [hG.ne']
    ring
  rw [hcomb]
  have hcoef : (8 * Real.pi * G - c) / (4 * G) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hc.symm) (mul_ne_zero (by norm_num) hG.ne')
  have hpos_int : 0 < ∫ y : Fin 2 → ℝ,
      quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
        (poincareNullDir g) (poincareNullDir g) := by
    have hpe_cont : Continuous (poincareEdgeParam g 0) := by
      unfold poincareEdgeParam lorentzAction
      refine ((sl2c_to_lorentz g.2).val.mulVecLin.toContinuousLinearMap.continuous.comp ?_).add
        continuous_const
      refine continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
    have hq_eq : (fun y : Fin 2 → ℝ =>
        quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) =
        fun y => (∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g 0 y)) ^ 2 :=
      funext fun y => quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir g)
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g)) := by
      rw [hq_eq]
      exact (cont_sum Finset.univ fun a _ => continuous_const.mul
        ((contDiffOn_univ.mp (smooth_pd isOpen_univ hφ.contDiffOn a)).continuous.comp hpe_cont)).pow 2
    have hnn : ∀ y : Fin 2 → ℝ,
        0 ≤ quad (canonicalScalarStress M φ (poincareEdgeParam g 0 y))
          (poincareNullDir g) (poincareNullDir g) := fun y => by
      rw [quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir g)]
      exact sq_nonneg _
    have hpe0 : poincareEdgeParam g 0 0 = x₁ := by
      unfold poincareEdgeParam lorentzAction
      have h0 : stdEdgeParam 0 (0 : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
      rw [h0, Matrix.mulVec_zero, zero_add]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont (hint g 0) hnn ?_
    rw [hpe0, quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir g)]
    exact pow_ne_zero 2 hA
  exact mul_ne_zero hcoef hpos_int.ne'

theorem wrong_coupling_concrete_witness :
    let φ := cutMassiveWave 1 one_pos
    let M := 2 * Real.pi * 1
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    (0 : ℝ) ≠ 8 * Real.pi * 1 ∧
    AdmissiblePerturbation h ∧
    ContDiff ℝ ∞ φ ∧
    (∀ x, flatDalembertian φ x = M ^ 2 * φ x) ∧
    (∃ x₀, canonicalScalarStress M φ x₀ ≠ 0) ∧
    (∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g))) ∧
    (∀ x, linEinsteinMatrix h x = (0 : ℝ) • canonicalScalarStress M φ x) ∧
    (∃ g s, entropyAccel M φ g s + areaAccel h g s / (4 * 1) ≠ 0) := by
  intro φ M h
  have hc : (0 : ℝ) ≠ 8 * Real.pi * 1 := by
    have : (0 : ℝ) < 8 * Real.pi * 1 := by positivity
    exact this.ne
  have hφ : ContDiff ℝ ∞ φ := contDiff_cutMassiveWave 1 one_pos
  have hkg : ∀ x, flatDalembertian φ x = M ^ 2 * φ x := cutMassiveWave_kleinGordon 1 one_pos
  have hTne : ∃ x₀, canonicalScalarStress M φ x₀ ≠ 0 :=
    ⟨0, wald_corrected_plane_identity_witness.2.2.2.2.2⟩
  have hint : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)) :=
    fun g s => (cutMassiveWave_stress_and_sq_integrable 1 one_pos g s).1
  have heq : ∀ x, linEinsteinMatrix h x = (0 : ℝ) • canonicalScalarStress M φ x := fun x => by
    rw [linEinsteinMatrix_zero, zero_smul]
  exact ⟨hc, admissible_zero, hφ, hkg, hTne, hint, heq,
    wrong_coupling_breaks_statement_one one_pos hc admissible_zero hφ hkg hTne hint heq⟩

theorem wrong_coupling_rescaled_solution {M G c : ℝ}
    (hG : 0 < G) (hc : c ≠ 8 * Real.pi * G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : AdmissiblePerturbation h)
    {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (heom : ∀ x, flatDalembertian φ x = M ^ 2 * φ x)
    (hTne : ∃ x₀ : Fin 4 → ℝ, canonicalScalarStress M φ x₀ ≠ 0)
    (hint : ∀ g s, Integrable (fun y : Fin 2 → ℝ =>
      quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g)))
    (heq : ∀ x, linEinsteinMatrix h x = (8 * Real.pi * G) • canonicalScalarStress M φ x) :
    let h' := fun x => (c / (8 * Real.pi * G)) • h x
    AdmissiblePerturbation h' ∧
    (∀ x, linEinsteinMatrix h' x = c • canonicalScalarStress M φ x) ∧
    (∃ g s, entropyAccel M φ g s + areaAccel h' g s / (4 * G) ≠ 0) := by
  intro h'
  have hh' : AdmissiblePerturbation h' := admissible_smul (c / (8 * Real.pi * G)) hh
  have heq' : ∀ x, linEinsteinMatrix h' x = c • canonicalScalarStress M φ x := fun x => by
    rw [linEinsteinMatrix_smul hh.smooth, heq x, smul_smul]
    have h8 : 8 * Real.pi * G ≠ 0 := by positivity
    rw [div_mul_cancel₀ c h8]
  exact ⟨hh', heq', wrong_coupling_breaks_statement_one hG hc hh' hφ heom hTne hint heq'⟩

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

private theorem massShell_im_zero_imp_eq_zero {m : ℝ} (hm : 0 < m) {F : Momentum → ℂ}
    (hF_cont : Continuous F) (hF_int : Integrable F (volume : Measure Momentum))
    (him0 : ∀ (t : ℝ) (xsp : Momentum),
      (∫ p : Momentum,
        Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
          conj (F p)
        ∂massShellMeasure m hm).im = 0) :
    ∀ p : Momentum, F p = 0 := by
  set ρ : Momentum → ℝ := fun p => 1 / (2 * onShellEnergy m hm p)
  have hρ_cont : Continuous ρ :=
    continuous_const.div (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
      fun p => mul_ne_zero two_ne_zero (onShellEnergy_pos m hm p).ne'
  have hGt_zero : ∀ (t : ℝ) (p : Momentum),
      ((ρ p : ℝ) : ℂ) *
        (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * conj (F p) -
          Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * F (-p)) = 0 := by
    intro t
    set G : Momentum → ℂ := fun p =>
      ((ρ p : ℝ) : ℂ) *
        (Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * conj (F p) -
          Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * F (-p))
    have hG_cont : Continuous G := by
      have hph1 : Continuous (fun p : Momentum =>
          Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)).mul continuous_const)
      have hph2 : Continuous (fun p : Momentum =>
          Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)).neg.mul continuous_const)
      exact (Complex.continuous_ofReal.comp hρ_cont).mul
        ((hph1.mul (Complex.continuous_conj.comp hF_cont)).sub
          (hph2.mul (hF_cont.comp continuous_neg)))
    have hG_int : Integrable G (volume : Measure Momentum) := by
      have hF_neg_int : Integrable (fun p : Momentum => F (-p)) (volume : Measure Momentum) :=
        hF_int.comp_neg
      have hdom : Integrable (fun p : Momentum => (1 / (2 * m)) * (‖F p‖ + ‖F (-p)‖))
          (volume : Measure Momentum) :=
        (hF_int.norm.add hF_neg_int.norm).const_mul (1 / (2 * m))
      refine hdom.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (massShellDensity_pos m hm p).le]
      have h1 : ‖Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          conj (F p)‖ = ‖F p‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
      have h2 : ‖Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) *
          F (-p)‖ = ‖F (-p)‖ := by
        have : -(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I =
            ((-(2 * Real.pi * t * onShellEnergy m hm p) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine mul_le_mul (massShellDensity_le m hm p) ?_ (norm_nonneg _) (by positivity)
      exact (norm_sub_le _ _).trans_eq (by rw [h1, h2])
    have hG_fi : ∀ xsp : Momentum, FourierTransform.fourierInv G xsp = 0 := by
      intro xsp
      set I1 : ℂ := ∫ p : Momentum,
        Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
          conj (F p)
        ∂massShellMeasure m hm
      have hI1_im : I1.im = 0 := him0 t xsp
      have hI1_eq : I1 = ∫ p : Momentum,
          ((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
              conj (F p)) := by
        dsimp only [I1]
        unfold massShellMeasure
        rw [integral_withDensity_eq_integral_toReal_smul
          hρ_cont.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        have hρ_nn : 0 ≤ ρ p := (massShellDensity_pos m hm p).le
        dsimp only []
        rw [ENNReal.toReal_ofReal hρ_nn, Complex.real_smul]
      have hI1_int : Integrable (fun p : Momentum =>
          ((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
              conj (F p))) (volume : Measure Momentum) := by
        refine (hF_int.norm.const_mul (1 / (2 * m))).mono' ?_ (ae_of_all _ fun p => ?_)
        · exact ((Complex.continuous_ofReal.comp hρ_cont).mul
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul ((continuous_const.mul (onShellEnergy_contDiff m hm).continuous).add
                  (continuous_const.inner continuous_id)))).mul continuous_const)).mul
              (Complex.continuous_conj.comp hF_cont))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (massShellDensity_pos m hm p).le,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (massShellDensity_le m hm p) (norm_nonneg _)
      have hconj_pt : ∀ p : Momentum,
          conj (((ρ (-p) : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm (-p) + inner ℝ xsp (-p)) : ℝ) * Complex.I) *
              conj (F (-p)))) =
          ((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * inner ℝ xsp p : ℝ) * Complex.I) *
              (Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * F (-p))) := by
        intro p
        have hω : onShellEnergy m hm (-p) = onShellEnergy m hm p := by
          simp [onShellEnergy, norm_neg]
        have hd : ρ (-p) = ρ p := by dsimp only [ρ]; rw [hω]
        rw [hd, hω, inner_neg_right]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← Complex.exp_conj,
          Complex.conj_I]
        have hexp_eq :
            Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + -inner ℝ xsp p) : ℝ) * -Complex.I) =
              Complex.exp ((2 * Real.pi * inner ℝ xsp p : ℝ) * Complex.I) *
                Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]
          apply congrArg Complex.exp
          push_cast; ring
        rw [hexp_eq]
        ring
      have hI1_conj : conj I1 = ∫ p : Momentum,
          ((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * inner ℝ xsp p : ℝ) * Complex.I) *
              (Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * F (-p))) := by
        rw [hI1_eq, ← integral_conj]
        have hneg := integral_neg_eq_self (fun p : Momentum =>
          conj (((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
              conj (F p)))) (volume : Measure Momentum)
        rw [← hneg]
        exact integral_congr_ae (ae_of_all _ hconj_pt)
      have hdiff : I1 - conj I1 = 0 := by
        apply Complex.ext
        · simp
        · simp [hI1_im]
      have hI1_int2 : Integrable (fun p : Momentum =>
          ((ρ p : ℝ) : ℂ) *
            (Complex.exp ((2 * Real.pi * inner ℝ xsp p : ℝ) * Complex.I) *
              (Complex.exp (-(2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) * F (-p))))
          (volume : Measure Momentum) :=
        ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hI1_int).comp_neg).congr
          (ae_of_all _ hconj_pt)
      rw [Real.fourierInv_eq']
      rw [← hdiff, hI1_conj, hI1_eq, ← integral_sub hI1_int hI1_int2]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only []
      rw [smul_eq_mul, real_inner_comm p xsp]
      dsimp only [G]
      have hexp : Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ p xsp) : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * inner ℝ p xsp : ℝ) * Complex.I) *
            Complex.exp ((2 * Real.pi * t * onShellEnergy m hm p : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        apply congrArg Complex.exp
        push_cast; ring
      rw [hexp]
      ring
    have hG_f : FourierTransform.fourier G = 0 := by
      funext xsp
      change FourierTransform.fourier G xsp = 0
      rw [Real.fourier_eq']
      have h := hG_fi (-xsp)
      rw [Real.fourierInv_eq'] at h
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      apply congrArg (· • G p)
      apply congrArg Complex.exp
      rw [inner_neg_right]
      push_cast; ring
    have hinv : FourierTransform.fourier (FourierTransform.fourierInv G) = G :=
      hG_cont.fourier_fourierInv_eq hG_int (by rw [hG_f]; exact integrable_zero _ _ _)
    have hfi0 : FourierTransform.fourierInv G = 0 := funext hG_fi
    have hf0 : FourierTransform.fourier (0 : Momentum → ℂ) = 0 := by
      funext p
      change FourierTransform.fourier (0 : Momentum → ℂ) p = 0
      rw [Real.fourier_eq']
      simp
    have hG0 : G = 0 := by rw [← hinv, hfi0, hf0]
    intro p
    exact congrFun hG0 p
  intro p
  have hd_ne : ((ρ p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (massShellDensity_pos m hm p).ne'
  have h0 := (mul_eq_zero.mp (hGt_zero 0 p)).resolve_left hd_ne
  have hq := (mul_eq_zero.mp (hGt_zero (1 / (4 * onShellEnergy m hm p)) p)).resolve_left hd_ne
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul] at h0
  have harg : (2 * Real.pi * (1 / (4 * onShellEnergy m hm p)) * onShellEnergy m hm p : ℝ) =
      Real.pi / 2 := by
    have hω := (onShellEnergy_pos m hm p).ne'
    field_simp [hω]; ring
  rw [harg] at hq
  have hexp_pos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl,
      Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have hexp_neg : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (-(Real.pi / 2 : ℂ)) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [hexp_pos, hexp_neg] at hq
  have hconj0 : conj (F p) = 0 := by
    have hsum : Complex.I * (2 * conj (F p)) = 0 := by
      linear_combination hq + Complex.I * h0
    have h2c : (2 : ℂ) * conj (F p) = 0 := (mul_eq_zero.mp hsum).resolve_left Complex.I_ne_zero
    exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  have := congrArg conj hconj0
  simpa only [Complex.conj_conj, map_zero] using this

private theorem massShellRestriction_eq_zero_of_classicalWave_eq_zero
    {m : ℝ} (hm : 0 < m) {f : SchwartzSpace4}
    (hzero : ∀ x : Fin 4 → ℝ, classicalWaveFromTest m hm f x = 0) :
    massShellRestriction m hm f = 0 := by
  have hF_sch : massShellRestrictionFn m hm f = ⇑(massShellRestrictionSchwartz m hm f) :=
    funext fun p => (massShellRestrictionSchwartz_eq m hm f p).symm
  have hF_int : Integrable (massShellRestrictionFn m hm f) (volume : Measure Momentum) := by
    rw [hF_sch]
    exact (massShellRestrictionSchwartz m hm f).integrable
  have hF_cont : Continuous (massShellRestrictionFn m hm f) :=
    massShellRestrictionFn_continuous m hm f
  have him0 : ∀ (t : ℝ) (xsp : Momentum),
      (∫ p : Momentum,
        Complex.exp ((2 * Real.pi * (t * onShellEnergy m hm p + inner ℝ xsp p) : ℝ) * Complex.I) *
          conj (massShellRestrictionFn m hm f p)
        ∂massShellMeasure m hm).im = 0 := by
    intro t xsp
    set x : Fin 4 → ℝ := ![t, xsp 0, xsp 1, xsp 2]
    have hx := hzero x
    unfold classicalWaveFromTest at hx
    have hc : (1 / Real.sqrt (2 * Real.pi)) * 2 ≠ 0 := by positivity
    have hmul : ((1 / Real.sqrt (2 * Real.pi)) * 2) *
        (∫ p : Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) *
            Complex.I) * conj (massShellRestrictionFn m hm f p)
          ∂massShellMeasure m hm).im = 0 := by linarith
    have him := (mul_eq_zero.mp hmul).resolve_left hc
    rw [← him]
    apply congrArg Complex.im
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hinner : inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) =
        t * onShellEnergy m hm p + inner ℝ xsp p := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, x, massShellEmbed]
      ring
    dsimp only []
    rw [hinner]
  have hF_zero : ∀ p : Momentum, massShellRestrictionFn m hm f p = 0 :=
    massShell_im_zero_imp_eq_zero hm hF_cont hF_int him0
  apply Lp.ext
  filter_upwards [(massShellRestrictionFn_memLp m hm f).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)] with p hp h0p
  change ((massShellRestrictionFn_memLp m hm f).toLp _ : Lp ℂ 2 (massShellMeasure m hm)) p =
    (0 : Lp ℂ 2 (massShellMeasure m hm)) p
  rw [hp, h0p]
  exact hF_zero p

theorem uncut_waves_araki_entropy_flat_ambiguity {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : Position → ℝ) ∧
      massShellRestriction m hm f ≠ 0 ∧
      AdmissiblePerturbation h ∧
      (∀ g s, areaAccel h g s = 0) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareShiftedWedge g b →
        ∃ D : ℝ → ℝ,
          (∀ s ≤ b,
            (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s ∧
              S.phi = vacuum (OneParticleSpace m hm) ∧
              S.psi = wedgeWeylState m hm f) ∧
            (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
              S.M = poincareShiftedWedgeVN m hm g s →
              S.phi = vacuum (OneParticleSpace m hm) →
              S.psi = wedgeWeylState m hm f →
              arakiRelativeEntropy S = ENNReal.ofReal (D s))) ∧
          (∀ s : ℝ, deriv (deriv D) s + areaAccel h g s / (4 * G) = 0)) ∧
      (∀ g b, Function.support (f : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' poincareOppositeWedge g b →
        ∀ s ≥ b,
          (∃ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s ∧
            S.phi = vacuum (OneParticleSpace m hm) ∧
            S.psi = wedgeWeylState m hm f) ∧
          (∀ S : RelativeCyclicSeparatingData (ScalarFockSpace m hm),
            S.M = poincareShiftedWedgeVN m hm g s →
            S.phi = vacuum (OneParticleSpace m hm) →
            S.psi = wedgeWeylState m hm f →
            arakiRelativeEntropy S = 0) ∧
          deriv (deriv (fun _ : ℝ => (0 : ℝ))) s + areaAccel h g s / (4 * G) = 0) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareShiftedWedge g b) ∧
      (∃ g b, Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareOppositeWedge g b) ∧
      (∃ x : Fin 4 → ℝ,
        linEinsteinMatrix h x ≠
          (8 * Real.pi * G) •
            canonicalScalarStress (2 * Real.pi * m) (classicalWaveFromTest m hm f) x) := by
  intro h
  obtain ⟨f, g₀, hsf, -, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting m hm
  have hfne : massShellRestriction m hm f ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have harea0 : ∀ g s, areaAccel h g s = 0 := fun g s => by
    unfold areaAccel
    have h0 : ∀ τ y, pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam τ y) 3 3 = 0 := fun τ y => by
      dsimp only [h]; rw [pullbackPerturbation_zero]; simp
    simp_rw [h0]
    have hd : deriv (deriv (fun _ : ℝ => (0 : ℝ))) s = 0 := by
      have h1 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
      rw [h1, deriv_const]
    simp only [hd, integral_zero, mul_zero]
  have h4G : (4 * G) ≠ 0 := mul_ne_zero (by norm_num) hG.ne'
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : Position)
  let L : ℝ := max Rf 0 + 2
  have hL_ge : 2 ≤ L := by dsimp [L]; linarith [le_max_right Rf 0]
  have hcoord_f : ∀ x ∈ Function.support (f : Position → ℝ), ∀ j : Fin 4, |x j| ≤ L := by
    intro x hx j
    have hball := hRf (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal)) x j).trans hball
    simpa only [Real.norm_eq_abs] using h1.trans (by dsimp [L]; linarith [le_max_left Rf 0])
  refine ⟨f, hsf, hfne, admissible_zero, harea0, ?_, ?_, ?_, ?_, ?_⟩
  · intro g b hfb
    let f' : SchwartzSpace4 := poincareActTestFn g⁻¹ f
    have hsb_vec : ∀ s : ℝ, s • stdNullVec = ![s, s, 0, 0] := fun s => by
      ext i; fin_cases i <;> simp [stdNullVec]
    have hf'Wb : Function.support (f' : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![b, b, 0, 0] := by
      have hsub := support_poincareActTestFn_inv_subset g (shiftedRindlerWedge (b • stdNullVec)) f hfb
      simpa only [hsb_vec b] using hsub
    let E_null : ℝ := 4 * Real.pi ^ 2 *
      ∫ p : Momentum, (onShellEnergy m hm p + p 0) * ‖massShellRestrictionFn m hm f' p‖ ^ 2
        ∂(massShellMeasure m hm)
    let D_null : ℝ → ℝ := fun s => wedgeCoherentModularEnergy m hm f' - s * E_null
    obtain ⟨hrel, _, hD1, hD2⟩ := null_shift_wedge_relative_entropy_derivatives m hm f' hf'Wb
    refine ⟨D_null, fun s hsb => ?_, fun s => ?_⟩
    · obtain ⟨hfs, hval, _⟩ := hrel s hsb
      let S_std := shiftedWedgeWeylRelativeData m hm ![s, s, 0, 0] f' hfs
      let V := FreeScalarLocalAlgebras.poincareFockEquiv m hm g
      let S_conj := conjRelativeData V S_std
      have hM_eq : S_conj.M = poincareShiftedWedgeVN m hm g s := by
        change conjVonNeumannAlgebra V (shiftedWedgeVN m hm ![s, s, 0, 0]) =
          bicommutantVN (regionAlgebra m hm (poincareActOnRegion g (shiftedRindlerWedge (s • stdNullVec))))
        rw [hsb_vec s]
        exact (poincareShiftedWedgeVN_eq_conj m hm g (shiftedRindlerWedge ![s, s, 0, 0])).symm
      have hphi_eq : S_conj.phi = vacuum (OneParticleSpace m hm) :=
        poincareFockEquiv_vacuum m hm g
      have hpsi_eq : S_conj.psi = wedgeWeylState m hm f :=
        poincareFockEquiv_wedgeWeylState_inv m hm g f
      refine ⟨⟨S_conj, hM_eq, hphi_eq, hpsi_eq⟩, fun S hSM hSphi hSpsi => ?_⟩
      rw [arakiRelativeEntropy_eq_of_same_data (hSM.trans hM_eq.symm)
        (hSphi.trans hphi_eq.symm) (hSpsi.trans hpsi_eq.symm),
        arakiRelativeEntropy_conjRelativeData V S_std, hval]
    · have hd1 : deriv _ = fun _ => _ := funext fun u => (hD1 u).deriv
      rw [hd1, (hD2 s).deriv, harea0 g s, zero_add, div_eq_iff h4G, zero_mul]
  · intro g b hfb s hsb
    have hsb_vec : ∀ u : ℝ, u • stdNullVec = ![u, u, 0, 0] := fun u => by
      ext i; fin_cases i <;> simp [stdNullVec]
    have hleft_mono : shiftedLeftRindlerWedge (b • stdNullVec) ⊆
        shiftedLeftRindlerWedge (s • stdNullVec) := by
      intro x hx
      rw [hsb_vec b] at hx
      rw [hsb_vec s]
      change |x 0 - b| < -(x 1 - b) at hx
      change |x 0 - s| < -(x 1 - s)
      rw [abs_lt] at hx ⊢
      constructor <;> linarith
    have hleft_eq : shiftedLeftRindlerWedge (s • stdNullVec) =
        poincareActOnRegion (s • stdNullVec, 1) leftRindlerWedge := by
      ext x
      constructor
      · intro hx
        refine ⟨x - s • stdNullVec, hx, ?_⟩
        change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (x - s • stdNullVec) + s • stdNullVec = x
        rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
      · rintro ⟨y, hy, rfl⟩
        change |((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + s • stdNullVec) 0 -
            (s • stdNullVec) 0| <
          -(((sl2c_to_lorentz (1 : SL2C)).val.mulVec y + s • stdNullVec) 1 -
            (s • stdNullVec) 1)
        rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
        simpa [leftRindlerWedge] using hy
    let shift : PoincareCover := (s • stdNullVec, 1)
    let gs : PoincareCover := g * shift
    have hopp_sub : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' poincareActOnRegion gs leftRindlerWedge := by
      refine hfb.trans (Set.preimage_mono ?_)
      dsimp only [gs]
      rw [poincareOppositeWedge, poincareActOnRegion_mul, ← hleft_eq]
      exact Set.image_mono hleft_mono
    let f'' : SchwartzSpace4 := poincareActTestFn gs⁻¹ f
    have hf''L : Function.support (f'' : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge :=
      support_poincareActTestFn_inv_subset gs leftRindlerWedge f hopp_sub
    have hWf''_comm : wedgeWeylUnitary m hm f'' ∈ (wedgeVN m hm).commutant := by
      have hmemL : wedgeWeylUnitary m hm f'' ∈ leftWedgeVN m hm :=
        le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
          (WithLp.ofLp ⁻¹' leftRindlerWedge) f'' hf''L 1)
      have hdual := bisognano_wichmann_wedge_haag_duality m hm
      exact Set.mem_of_mem_of_subset hmemL hdual.symm.subset
    let u : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := wedgeWeylUnitary m hm f''
    let uStar : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := star u
    have huL : uStar * u = 1 := wedgeWeylUnitary_star_mul m hm f''
    have huR : u * uStar = 1 := wedgeWeylUnitary_mul_star m hm f''
    let S_std : RelativeCyclicSeparatingData (ScalarFockSpace m hm) :=
      { M := wedgeVN m hm
        phi := vacuum (OneParticleSpace m hm)
        psi := wedgeWeylState m hm f''
        norm_phi := vacuum_norm _
        norm_psi := wedgeWeylState_norm m hm f''
        cyclic_phi := wedge_vacuum_cyclic m hm
        separating_phi := wedge_vacuum_separating m hm
        cyclic_psi := by
          let U_equiv : ScalarFockSpace m hm ≃ₗᵢ[ℂ] ScalarFockSpace m hm :=
            { toFun := u
              invFun := uStar
              map_add' := map_add u
              map_smul' := map_smul u
              left_inv := fun x => by change (uStar * u) x = x; rw [huL]; rfl
              right_inv := fun x => by change (u * uStar) x = x; rw [huR]; rfl
              norm_map' := fun x => by
                change ‖u x‖ = ‖x‖
                have hsq : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
                  have h1 : (‖u x‖ ^ 2 : ℂ) = inner ℂ (u x) (u x) := by
                    rw [inner_self_eq_norm_sq_to_K]; rfl
                  have h2 : (‖x‖ ^ 2 : ℂ) = inner ℂ x x := by
                    rw [inner_self_eq_norm_sq_to_K]; rfl
                  have h3 : inner ℂ (u x) (u x) = inner ℂ x x := by
                    rw [← ContinuousLinearMap.adjoint_inner_right u,
                      ← ContinuousLinearMap.star_eq_adjoint]
                    change inner ℂ x ((uStar * u) x) = _
                    rw [huL]; rfl
                  exact_mod_cast (h1.trans h3).trans h2.symm
                have hfac : (‖u x‖ - ‖x‖) * (‖u x‖ + ‖x‖) = 0 := by linarith
                rcases mul_eq_zero.mp hfac with hsub | hadd <;>
                  linarith [norm_nonneg (u x), norm_nonneg x] }
          have hset : {v : ScalarFockSpace m hm |
              ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
                a ∈ wedgeVN m hm ∧ a (wedgeWeylState m hm f'') = v} =
              U_equiv '' {v : ScalarFockSpace m hm |
                ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
                  a ∈ wedgeVN m hm ∧ a (vacuum (OneParticleSpace m hm)) = v} := by
            ext v
            constructor
            · rintro ⟨a, ha, rfl⟩
              refine ⟨a (vacuum _), ⟨a, ha, rfl⟩, ?_⟩
              have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWf''_comm) a ha
              exact (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
                T (vacuum _)) hcomm).symm
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              refine ⟨a, ha, ?_⟩
              have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWf''_comm) a ha
              exact congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
                T (vacuum _)) hcomm
          rw [hset]
          exact U_equiv.surjective.denseRange.dense_image U_equiv.continuous
            (wedge_vacuum_cyclic m hm)
        separating_psi := by
          intro a ha h0
          have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWf''_comm) a ha
          have h1 : u (a (vacuum (OneParticleSpace m hm))) = 0 := by
            have := (congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
              T (vacuum _)) hcomm).symm
            exact this.trans h0
          have h2 : a (vacuum (OneParticleSpace m hm)) = 0 := by
            have := congrArg uStar h1
            rw [map_zero] at this
            change (uStar * u) (a (vacuum _)) = 0 at this
            rwa [huL] at this
          exact wedge_vacuum_separating m hm a ha h2 }
    have haraki0 : arakiRelativeEntropy S_std = 0 := by
      rw [arakiRelativeEntropy_eq_zero_iff]
      intro a ha
      let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp hWf''_comm) a ha
      change inner ℂ (u Ω) (a (u Ω)) = inner ℂ Ω (a Ω)
      have ha_u : a (u Ω) = u (a Ω) :=
        congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Ω) hcomm
      rw [ha_u, ← ContinuousLinearMap.adjoint_inner_right u, ← ContinuousLinearMap.star_eq_adjoint]
      change inner ℂ Ω ((uStar * u) (a Ω)) = _
      rw [huL]; rfl
    let V := FreeScalarLocalAlgebras.poincareFockEquiv m hm gs
    let S_conj := conjRelativeData V S_std
    have hM_eq : S_conj.M = poincareShiftedWedgeVN m hm g s := by
      change conjVonNeumannAlgebra V (wedgeVN m hm) =
        bicommutantVN (regionAlgebra m hm (poincareActOnRegion g (shiftedRindlerWedge (s • stdNullVec))))
      rw [shiftedRindlerWedge_eq_poincareAct]
      have hact : poincareActOnRegion g (poincareActOnRegion shift rightRindlerWedge) =
          poincareActOnRegion gs rightRindlerWedge := (poincareActOnRegion_mul g shift rightRindlerWedge).symm
      change conjVonNeumannAlgebra V (wedgeVN m hm) =
        bicommutantVN (regionAlgebra m hm (poincareActOnRegion g (poincareActOnRegion shift rightRindlerWedge)))
      rw [hact]
      exact (poincareShiftedWedgeVN_eq_conj m hm gs rightRindlerWedge).symm
    have hphi_eq : S_conj.phi = vacuum (OneParticleSpace m hm) :=
      poincareFockEquiv_vacuum m hm gs
    have hpsi_eq : S_conj.psi = wedgeWeylState m hm f :=
      poincareFockEquiv_wedgeWeylState_inv m hm gs f
    refine ⟨⟨S_conj, hM_eq, hphi_eq, hpsi_eq⟩, fun S hSM hSphi hSpsi => ?_, ?_⟩
    · rw [arakiRelativeEntropy_eq_of_same_data (hSM.trans hM_eq.symm)
        (hSphi.trans hphi_eq.symm) (hSpsi.trans hpsi_eq.symm),
        arakiRelativeEntropy_conjRelativeData V S_std, haraki0]
    · have hd : deriv (deriv (fun _ : ℝ => (0 : ℝ))) s = 0 := by
        have h1 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
        rw [h1, deriv_const]
      rw [hd, harea0 g s, zero_add, div_eq_iff h4G, zero_mul]
  · refine ⟨(![0, -(3 * L), 0, 0], 1), 0, fun x hx => ?_⟩
    have h0 := hcoord_f x hx 0
    have h1 := hcoord_f x hx 1
    change WithLp.ofLp x ∈ poincareActOnRegion (![0, -(3 * L), 0, 0], 1)
      (shiftedRindlerWedge ((0 : ℝ) • stdNullVec))
    rw [zero_smul, shiftedRindlerWedge_zero, ← shiftedRindlerWedge_eq_poincareAct]
    change |x 0 - 0| < x 1 - -(3 * L)
    have h1lo := (abs_le.mp h1).1
    rw [sub_zero]; linarith
  · refine ⟨(![0, 3 * L, 0, 0], 1), 0, fun x hx => ?_⟩
    have h0 := hcoord_f x hx 0
    have h1 := hcoord_f x hx 1
    refine ⟨WithLp.ofLp x - ![0, 3 * L, 0, 0], ?_, ?_⟩
    · change |(x 0 - 0) - ((0 : ℝ) • stdNullVec) 0| <
        -((x 1 - 3 * L) - ((0 : ℝ) • stdNullVec) 1)
      have h1hi := (abs_le.mp h1).2
      simp only [zero_smul, Pi.zero_apply, sub_zero]
      linarith
    · change (sl2c_to_lorentz (1 : SL2C)).val.mulVec (WithLp.ofLp x - ![0, 3 * L, 0, 0]) +
        ![0, 3 * L, 0, 0] = WithLp.ofLp x
      rw [map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec, sub_add_cancel]
  · by_contra hall
    push Not at hall
    have hφ0 : ∀ x : Fin 4 → ℝ, classicalWaveFromTest m hm f x = 0 := by
      intro x
      have hx := hall x
      rw [linEinsteinMatrix_zero] at hx
      have h00 := congrFun (congrFun hx.symm 0) 0
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h00
      have h8G : 8 * Real.pi * G ≠ 0 := by positivity
      have hT00 : canonicalScalarStress (2 * Real.pi * m) (classicalWaveFromTest m hm f) x 0 0 = 0 :=
        (mul_eq_zero.mp h00).resolve_left h8G
      unfold canonicalScalarStress scalarStressEnergy scalarKinetic at hT00
      dsimp only [] at hT00
      rw [minkowskiMat_inv_four] at hT00
      simp only [Matrix.of_apply, Fin.sum_univ_four, minkowskiMat, minkowskiDiag] at hT00
      norm_num at hT00
      have hMpos : 0 < (2 * Real.pi * m) ^ 2 := by positivity
      have hsq0 : (classicalWaveFromTest m hm f x) ^ 2 = 0 := by
        nlinarith [sq_nonneg (pd 0 (classicalWaveFromTest m hm f) x),
          sq_nonneg (pd 1 (classicalWaveFromTest m hm f) x),
          sq_nonneg (pd 2 (classicalWaveFromTest m hm f) x),
          sq_nonneg (pd 3 (classicalWaveFromTest m hm f) x),
          sq_nonneg (classicalWaveFromTest m hm f x)]
      exact sq_eq_zero_iff.mp hsq0
    exact hfne (massShellRestriction_eq_zero_of_classicalWave_eq_zero hm hφ0)

theorem uncut_classical_wave_flat_ambiguity {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    let φ := cutMassiveWave m hm
    let M := 2 * Real.pi * m
    let h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := 0
    AdmissiblePerturbation h ∧
    (∀ g s,
      (∀ y : Fin 2 → ℝ,
        2 + |poincareEdgeParam g s y 0| <
          ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
            poincareEdgeParam g s y 3] : Momentum)‖) →
      entropyAccel M φ g s + areaAccel h g s / (4 * G) = 0) ∧
    (∃ g s, ∀ y : Fin 2 → ℝ,
      2 + |poincareEdgeParam g s y 0| <
        ‖(WithLp.toLp 2 ![poincareEdgeParam g s y 1, poincareEdgeParam g s y 2,
          poincareEdgeParam g s y 3] : Momentum)‖) ∧
    linEinsteinMatrix h 0 ≠ (8 * Real.pi * G) • canonicalScalarStress M φ 0 := by
  intro φ M h
  have h4G : (4 * G) ≠ 0 := mul_ne_zero (by norm_num) hG.ne'
  have harea0 : ∀ g s, areaAccel h g s = 0 := fun g s => by
    unfold areaAccel
    have h0 : ∀ τ y, pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
        pullbackPerturbation g h (stdEdgeParam τ y) 3 3 = 0 := fun τ y => by
      dsimp only [h]; rw [pullbackPerturbation_zero]; simp
    simp_rw [h0]
    have hd : deriv (deriv (fun _ : ℝ => (0 : ℝ))) s = 0 := by
      have h1 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
      rw [h1, deriv_const]
    simp only [hd, integral_zero, mul_zero]
  refine ⟨admissible_zero, ?_, ?_, ?_⟩
  · intro g s hcone
    let U : Set (Fin 4 → ℝ) := {z | 2 + |z 0| < ‖(WithLp.toLp 2 ![z 1, z 2, z 3] : Momentum)‖}
    have hUopen : IsOpen U := by
      refine isOpen_lt (continuous_const.add (continuous_apply 0).abs) ?_
      exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_apply 3))
    have hφU : ∀ z ∈ U, φ z = 0 := fun z hz => cutMassiveWave_eq_zero_of_outside_cone m hm hz
    have hS0 : entropyAccel M φ g s = 0 := by
      unfold entropyAccel
      have hz : (fun y : Fin 2 → ℝ =>
          quad (canonicalScalarStress M φ (poincareEdgeParam g s y))
            (poincareNullDir g) (poincareNullDir g)) = fun _ => 0 := by
        funext y
        rw [quad_canonicalScalarStress_null (quad_minkowskiMat_poincareNullDir g)]
        have hsum : ∑ a : Fin 4, poincareNullDir g a * pd a φ (poincareEdgeParam g s y) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            rw [pd_congr hUopen hφU (hcone y) a, pd_const, mul_zero]
        rw [hsum]; ring
      rw [hz, integral_zero, mul_zero]
    rw [hS0, harea0 g s, zero_add, div_eq_iff h4G, zero_mul]
  · refine ⟨(![0, 3, 0, 0], 1), 0, fun y => ?_⟩
    have hpe : poincareEdgeParam (![0, 3, 0, 0], 1) 0 y = ![0, 3, y 0, y 1] := by
      ext i; fin_cases i <;> simp [poincareEdgeParam, stdEdgeParam, lorentzAction]
    rw [hpe]
    have h3 : (3 : ℝ) ≤ ‖(WithLp.toLp 2 ![3, y 0, y 1] : Momentum)‖ := by
      have := PiLp.norm_apply_le (p := (2 : ENNReal)) (WithLp.toLp 2 ![3, y 0, y 1] : Momentum) 0
      simpa [Real.norm_eq_abs] using this
    change 2 + |(0 : ℝ)| < ‖(WithLp.toLp 2 ![3, y 0, y 1] : Momentum)‖
    rw [abs_zero, add_zero]
    linarith
  · intro heq
    rw [linEinsteinMatrix_zero] at heq
    have hq := congrArg (fun B => quad B stdNullVec stdNullVec) heq.symm
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.zero_mulVec,
      dotProduct_zero] at hq
    have hT0 := (improved_tensor_plain_area_equivalence_fails_concrete hm hG one_ne_zero).2.2.2.1
    change (8 * Real.pi * G) * quad (canonicalScalarStress M φ 0) stdNullVec stdNullVec = 0 at hq
    rw [hT0] at hq
    have hpos : 0 < 8 * Real.pi * G * (4 * Real.pi ^ 2) := by positivity
    linarith

end UncutWavesControl

assert_pure_kernel stdNullVec
assert_pure_kernel stdEdgeParam
assert_pure_kernel poincareEdgeParam
assert_pure_kernel poincareNullDir
assert_pure_kernel linRicciMatrix
assert_pure_kernel linEinsteinMatrix
assert_pure_kernel pullbackPerturbation
assert_pure_kernel firstOrderArea
assert_pure_kernel areaAccel
assert_pure_kernel AdmissiblePerturbation
assert_pure_kernel flatDiv
assert_pure_kernel canonicalScalarStress
assert_pure_kernel improvementTerm
assert_pure_kernel improvedScalarStress
assert_pure_kernel conformalPerturb
assert_pure_kernel pureGaugePerturb
assert_pure_kernel entropyAccel
assert_pure_kernel waldCorrection
assert_pure_kernel waldCorrectionAccel
assert_pure_kernel compactBumpSpatial
assert_pure_kernel cutMassiveWave
assert_pure_kernel classicalWaveFromTest
assert_pure_kernel hertzScalar
assert_pure_kernel localizedGW
assert_pure_kernel alignedPlusPol
assert_pure_kernel alignedCrossPol
assert_pure_kernel alignedTTPlaneWave
assert_pure_kernel shiftedLeftRindlerWedge
assert_pure_kernel poincareShiftedWedge
assert_pure_kernel poincareOppositeWedge
assert_pure_kernel poincareShiftedWedgeVN

assert_pure_kernel improvementTerm_symm_and_conserved
assert_pure_kernel improvedScalarStress_symm_and_conserved
assert_pure_kernel linEinstein_conformalPerturb
assert_pure_kernel conformalPerturb_area_and_accel
assert_pure_kernel wald_corrected_plane_identity
assert_pure_kernel wald_corrected_plane_identity_witness
assert_pure_kernel improved_tensor_plane_discrepancy
assert_pure_kernel improved_tensor_plain_area_equivalence_fails_concrete
assert_pure_kernel wald_entropy_shift_equivalence_reduction
assert_pure_kernel wald_entropy_shift_witness
assert_pure_kernel linRiemann_pureGaugePerturb_eq_zero
assert_pure_kernel pureGaugePerturb_zero_both_sides
assert_pure_kernel pureGaugePerturb_compactSupport_firstOrderArea_zero
assert_pure_kernel pureGaugePerturb_nonzero_witness
assert_pure_kernel hertzScalar_smooth_and_massless_wave
assert_pure_kernel gravitational_wave_vacuum_zero_both_sides
assert_pure_kernel ttPlaneWave_aligned_and_decay_control
assert_pure_kernel wrong_coupling_breaks_statement_one
assert_pure_kernel wrong_coupling_concrete_witness
assert_pure_kernel wrong_coupling_rescaled_solution
assert_pure_kernel uncut_waves_araki_entropy_flat_ambiguity
assert_pure_kernel uncut_classical_wave_flat_ambiguity

assert_statement_coupled improvementTerm_symm_and_conserved
  [improvementTerm, flatDiv]
assert_statement_coupled improvedScalarStress_symm_and_conserved
  [improvedScalarStress, flatDiv, flatDalembertian]
assert_statement_coupled linEinstein_conformalPerturb
  [conformalPerturb, linRicci, linScalarCurvature, linEinstein, flatDalembertian]
assert_statement_coupled conformalPerturb_area_and_accel
  [conformalPerturb, linEinsteinMatrix, improvementTerm, firstOrderArea, areaAccel,
    waldCorrection, waldCorrectionAccel]
assert_statement_coupled wald_corrected_plane_identity
  [AdmissiblePerturbation, entropyAccel, areaAccel, waldCorrectionAccel,
    linEinsteinMatrix, improvedScalarStress]
assert_statement_coupled improved_tensor_plane_discrepancy
  [AdmissiblePerturbation, entropyAccel, areaAccel, waldCorrectionAccel,
    linEinsteinMatrix, improvedScalarStress]
assert_statement_coupled improved_tensor_plain_area_equivalence_fails_concrete
  [cutMassiveWave, canonicalScalarStress, improvementTerm, improvedScalarStress,
    conformalPerturb, entropyAccel, areaAccel, firstOrderArea, waldCorrectionAccel,
    linEinsteinMatrix]
assert_statement_coupled wald_entropy_shift_equivalence_reduction
  [AdmissiblePerturbation, conformalPerturb, linEinsteinMatrix, improvedScalarStress,
    canonicalScalarStress, entropyAccel, areaAccel, firstOrderArea,
    waldCorrection, waldCorrectionAccel]
assert_statement_coupled linRiemann_pureGaugePerturb_eq_zero
  [pureGaugePerturb, linRiemann, linRicci, linScalarCurvature, linEinsteinMatrix]
assert_statement_coupled pureGaugePerturb_zero_both_sides
  [pureGaugePerturb, AdmissiblePerturbation, linEinsteinMatrix, canonicalScalarStress,
    entropyAccel, areaAccel]
assert_statement_coupled pureGaugePerturb_compactSupport_firstOrderArea_zero
  [pureGaugePerturb, AdmissiblePerturbation, firstOrderArea, areaAccel]
assert_statement_coupled gravitational_wave_vacuum_zero_both_sides
  [localizedGW, AdmissiblePerturbation, lorenzDiv, metricTraceFlat, linEinsteinMatrix,
    linRiemann, areaAccel, entropyAccel]
assert_statement_coupled ttPlaneWave_aligned_and_decay_control
  [alignedTTPlaneWave, ttPlaneWave, linEinsteinMatrix, firstOrderArea, areaAccel,
    linRiemann, AdmissiblePerturbation]
assert_statement_coupled wrong_coupling_breaks_statement_one
  [AdmissiblePerturbation, flatDalembertian, canonicalScalarStress, linEinsteinMatrix,
    entropyAccel, areaAccel]
assert_statement_coupled wrong_coupling_rescaled_solution
  [AdmissiblePerturbation, flatDalembertian, canonicalScalarStress, linEinsteinMatrix,
    entropyAccel, areaAccel]
assert_statement_coupled uncut_waves_araki_entropy_flat_ambiguity
  [massShellRestriction, AdmissiblePerturbation, areaAccel, poincareShiftedWedge,
    poincareOppositeWedge, poincareShiftedWedgeVN, wedgeWeylState, arakiRelativeEntropy,
    linEinsteinMatrix, canonicalScalarStress, classicalWaveFromTest]
assert_statement_coupled uncut_classical_wave_flat_ambiguity
  [cutMassiveWave, AdmissiblePerturbation, entropyAccel, areaAccel,
    linEinsteinMatrix, canonicalScalarStress]

end PhysProof.EntropyAreaControls
