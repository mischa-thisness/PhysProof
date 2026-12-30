import PhysProof.Linter
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.Axioms.PoincareGroup
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Util.AssertNoSorry

/-! Linearized Area Identity — Under transverse decay, null Ricci plane integral equals minus area acceleration; gauge invariance and area linearization for first-order perturbations of flat Minkowski space only. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory Asymptotics
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.LinearizedAreaIdentity

section Definitions

def stdNullVec : Fin 4 → ℝ := ![1, 1, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ := ![s, s, y 0, y 1]

def edgePoint (x₀ : Fin 4 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![x₀ 0 + s, x₀ 1 + s, x₀ 2 + y 0, x₀ 3 + y 1]

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def pullbackPerturbation (g : PoincareCover)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let Λ := (sl2c_to_lorentz g.2).val
  Λᵀ * h (Λ *ᵥ x + g.1) * Λ

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

def nullDeriv (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pd 0 f x + pd 1 f x

def transverseDivField (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  nullDeriv (fun z => h z i 0 + h z i 1) x -
    (1 / 2) * pd i (fun z => quad (h z) stdNullVec stdNullVec) x

def inducedPlaneMetric (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => perturbedMetric h ε x (Fin.natAdd 2 i) (Fin.natAdd 2 j)

def inducedAreaDensity (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (inducedPlaneMetric h ε x).det

def poincareInducedPlaneMetric (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (ε s : ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Λ := (sl2c_to_lorentz g.2).val
  Matrix.of fun i j =>
    quad (perturbedMetric h ε (poincareEdgeParam g s y))
      (Λ *ᵥ Pi.single (Fin.natAdd 2 i) 1) (Λ *ᵥ Pi.single (Fin.natAdd 2 j) 1)

def firstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ, (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)

def areaFirstDeriv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)

def areaSecondDeriv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)

def areaAccel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    deriv (deriv (fun τ =>
      pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
      pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s

def pureGauge (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => pd a (fun z => ξ z b) x + pd b (fun z => ξ z a) x

def gaugeTransform (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h x + pureGauge ξ x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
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

end Definitions

section PrivateHelpers

private theorem minkowskiMat_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMat, minkowskiDiag, minkowskiMetric]

private theorem lorentz_mul_minkowski_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMat * Λ.valᵀ = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric]
  have hunit : IsUnit Λ.val.det := by rw [Λ.property.2.1]; exact isUnit_one
  have hsq : minkowskiMetric * minkowskiMetric = 1 := minkowskiMetric_sq_eq_one
  have hm : Λ.valᵀ * minkowskiMetric * Λ.val = minkowskiMetric := Λ.property.1
  have step1 : Λ.valᵀ * minkowskiMetric = minkowskiMetric * Λ.val⁻¹ := by
    calc Λ.valᵀ * minkowskiMetric
        = Λ.valᵀ * minkowskiMetric * Λ.val * Λ.val⁻¹ := by
          rw [Matrix.mul_assoc (Λ.valᵀ * minkowskiMetric), Matrix.mul_nonsing_inv _ hunit,
            Matrix.mul_one]
      _ = minkowskiMetric * Λ.val⁻¹ := by rw [hm]
  have step2 : Λ.valᵀ = minkowskiMetric * Λ.val⁻¹ * minkowskiMetric := by
    calc Λ.valᵀ = Λ.valᵀ * minkowskiMetric * minkowskiMetric := by
          rw [Matrix.mul_assoc, hsq, Matrix.mul_one]
      _ = minkowskiMetric * Λ.val⁻¹ * minkowskiMetric := by rw [step1]
  calc Λ.val * minkowskiMetric * Λ.valᵀ
      = Λ.val * minkowskiMetric * (minkowskiMetric * Λ.val⁻¹ * minkowskiMetric) := by rw [step2]
    _ = Λ.val * ((minkowskiMetric * minkowskiMetric) * Λ.val⁻¹) * minkowskiMetric := by
        simp only [Matrix.mul_assoc]
    _ = (Λ.val * Λ.val⁻¹) * minkowskiMetric := by rw [hsq, Matrix.one_mul]
    _ = minkowskiMetric := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]

private theorem lorentz_inv_metric_sum (Λ : RestrictedLorentzGroup) (α γ : Fin 4) :
    ∑ a : Fin 4, minkowskiMat a a * Λ.val α a * Λ.val γ a = minkowskiMat α γ := by
  have h := congrFun (congrFun (lorentz_mul_minkowski_transpose Λ) α) γ
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [← h]
  have hinner : ∀ a : Fin 4,
      (∑ b : Fin 4, Λ.val α b * minkowskiMat b a) * Λ.val γ a =
        minkowskiMat a a * Λ.val α a * Λ.val γ a := fun a => by
    rw [Finset.sum_eq_single a]
    · ring
    · intro b _ hba; rw [minkowskiMat_offdiag hba, mul_zero]
    · simp
  exact (Finset.sum_congr rfl fun a _ => hinner a).symm

private theorem lorentz_row0_sq_eq (Λ : RestrictedLorentzGroup) :
    Λ.val 0 0 ^ 2 = 1 + Λ.val 0 1 ^ 2 + Λ.val 0 2 ^ 2 + Λ.val 0 3 ^ 2 := by
  have h := lorentz_inv_metric_sum Λ 0 0
  simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag] at h
  norm_num at h
  linarith

private theorem lorentz_col0_sum_pos (Λ : RestrictedLorentzGroup) :
    0 < Λ.val 0 0 + Λ.val 0 1 := by
  have hsq := lorentz_row0_sq_eq Λ
  have h0 : 0 < Λ.val 0 0 := Λ.property.2.2
  nlinarith [sq_nonneg (Λ.val 0 2), sq_nonneg (Λ.val 0 3)]

private theorem lorentz_quad_minkowski (Λ : RestrictedLorentzGroup) (v : Fin 4 → ℝ) :
    quad minkowskiMat (Λ.val *ᵥ v) (Λ.val *ᵥ v) = quad minkowskiMat v v := by
  rw [← quad_congr Λ.val, minkowskiMat_eq_minkowskiMetric, Λ.property.1]

private theorem quad_minkowski_apply (v : Fin 4 → ℝ) :
    quad minkowskiMat v v = -(v 0 ^ 2) + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply,
    minkowskiDiag]
  norm_num
  ring

private theorem lorentz_spatial_sq_stdEdge (Λ : RestrictedLorentzGroup) (s : ℝ) (y : Fin 2 → ℝ) :
    let u := Λ.val *ᵥ stdEdgeParam s y
    u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = u 0 ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
  intro u
  have h := lorentz_quad_minkowski Λ (stdEdgeParam s y)
  rw [quad_minkowski_apply, quad_minkowski_apply] at h
  change -u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 =
    -(stdEdgeParam s y 0) ^ 2 + (stdEdgeParam s y 1) ^ 2 +
      (stdEdgeParam s y 2) ^ 2 + (stdEdgeParam s y 3) ^ 2 at h
  simp only [stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith

private theorem edgePoint_zero (s : ℝ) (y : Fin 2 → ℝ) :
    edgePoint 0 s y = stdEdgeParam s y := by
  ext i
  fin_cases i <;> simp [edgePoint, stdEdgeParam]

private theorem quad_stdNullVec (M : Matrix (Fin 4) (Fin 4) ℝ) :
    quad M stdNullVec stdNullVec = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, stdNullVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem contDiff_of_smooth_univ {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (a b : Fin 4) :
    ContDiff ℝ ∞ (fun x => h x a b) :=
  (contDiffOn_univ).1 (hh a b)

private theorem contDiff_edgePoint_y (x₀ : Fin 4 → ℝ) (s : ℝ) :
    ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => edgePoint x₀ s y) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff
  · exact contDiff_const.add (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff

private theorem hasDerivAt_edgePoint (x₀ : Fin 4 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    HasDerivAt (fun τ : ℝ => edgePoint x₀ τ y) stdNullVec s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [edgePoint, stdNullVec] using (hasDerivAt_const s (x₀ 0)).fun_add (hasDerivAt_id s)
  · simpa [edgePoint, stdNullVec] using (hasDerivAt_const s (x₀ 1)).fun_add (hasDerivAt_id s)
  · simpa [edgePoint, stdNullVec] using hasDerivAt_const s (x₀ 2 + y 0)
  · simpa [edgePoint, stdNullVec] using hasDerivAt_const s (x₀ 3 + y 1)

private theorem hasDerivAt_comp_edgePoint {f : (Fin 4 → ℝ) → ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    {y : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (edgePoint x₀ s y)) :
    HasDerivAt (fun τ : ℝ => f (edgePoint x₀ τ y)) (nullDeriv f (edgePoint x₀ s y)) s := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_edgePoint x₀ s y)
  have hvec : stdNullVec = (Pi.single (0 : Fin 4) (1 : ℝ)) + (Pi.single (1 : Fin 4) (1 : ℝ)) := by
    ext i; fin_cases i <;> simp [stdNullVec]
  rw [hvec, map_add] at hcomp
  exact hcomp

private def edgePointYDeriv (i : Fin 4) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => ContinuousLinearMap.proj (0 : Fin 2)
  | 3 => ContinuousLinearMap.proj (1 : Fin 2)

private theorem hasFDerivAt_edgePoint_y (x₀ : Fin 4 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (fun w : Fin 2 → ℝ => edgePoint x₀ s w)
      (ContinuousLinearMap.pi edgePointYDeriv) y := by
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · simpa [edgePoint, edgePointYDeriv] using hasFDerivAt_const (x₀ 0 + s) y
  · simpa [edgePoint, edgePointYDeriv] using hasFDerivAt_const (x₀ 1 + s) y
  · simpa [edgePoint, edgePointYDeriv] using
      (hasFDerivAt_const (x₀ 2) y).fun_add
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  · simpa [edgePoint, edgePointYDeriv] using
      (hasFDerivAt_const (x₀ 3) y).fun_add
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt

private theorem pd_comp_edgePoint {f : (Fin 4 → ℝ) → ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    {y : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (edgePoint x₀ s y)) (i : Fin 2) :
    pd i (fun w : Fin 2 → ℝ => f (edgePoint x₀ s w)) y =
      pd (Fin.natAdd 2 i) f (edgePoint x₀ s y) := by
  have hcomp := hf.hasFDerivAt.comp y (hasFDerivAt_edgePoint_y x₀ s y)
  change (fderiv ℝ (f ∘ fun w : Fin 2 → ℝ => edgePoint x₀ s w) y) (Pi.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, pd]
  congr 1
  fin_cases i <;> (ext j; fin_cases j <;> simp [edgePointYDeriv])

private theorem pd_comp_affine (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f (L *ᵥ x + v)) (c : Fin 4) :
    pd c (fun z => f (L *ᵥ z + v)) x = ∑ α : Fin 4, L α c * pd α f (L *ᵥ x + v) := by
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.mulVecLin L).toContinuousLinearMap
  have hA : HasFDerivAt (fun z => L *ᵥ z + v) A x := by
    simpa [A] using A.hasFDerivAt.fun_add (hasFDerivAt_const v x)
  have hcomp := hf.hasFDerivAt.comp x hA
  change (fderiv ℝ (f ∘ fun z : Fin 4 → ℝ => L *ᵥ z + v) x) (Pi.single c 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : A (Pi.single c (1 : ℝ)) = ∑ α : Fin 4, L α c • Pi.single α (1 : ℝ) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hvec, map_sum]
  exact Finset.sum_congr rfl fun α _ => by
    rw [map_smul, smul_eq_mul, pd]

private theorem pd_pd_comp_affine (L : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (a c : Fin 4) (x : Fin 4 → ℝ) :
    pd a (pd c (fun z => f (L *ᵥ z + v))) x =
      ∑ α : Fin 4, ∑ β : Fin 4, L α c * L β a * pd β (pd α f) (L *ᵥ x + v) := by
  have h1 : pd c (fun z => f (L *ᵥ z + v)) =
      fun z => ∑ α : Fin 4, L α c * pd α f (L *ᵥ z + v) := funext fun z =>
    pd_comp_affine L v (hf.differentiable (by simp) _) c
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => L *ᵥ z + v) :=
    (Matrix.mulVecLin L).toContinuousLinearMap.contDiff.add contDiff_const
  have hpd_s : ∀ α : Fin 4, ContDiff ℝ ∞ (pd α f) := fun α =>
    contDiffOn_univ.1 (smooth_pd isOpen_univ hf.contDiffOn α)
  have hdiff : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => pd α f (L *ᵥ z + v)) x := fun α =>
    ((hpd_s α).comp haff).differentiable (by simp) x
  rw [h1, pd_sum Finset.univ (fun α _ => (hdiff α).const_mul (L α c))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [pd_const_mul (L α c) (hdiff α),
    pd_comp_affine L v ((hpd_s α).differentiable (by simp) _) a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

private theorem pd_eq_deriv_line {f : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : Fin 4) :
    pd c f x = deriv (fun t : ℝ => f (x + t • Pi.single c 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single c (1 : ℝ)) (Pi.single c 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ)))
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single c (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • Pi.single c 1))
      (fderiv ℝ f x (Pi.single c 1)) 0 :=
    hfx.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

private theorem smooth_nullDeriv {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (nullDeriv f) :=
  (contDiffOn_univ.1 (smooth_pd isOpen_univ hf.contDiffOn 0)).add
    (contDiffOn_univ.1 (smooth_pd isOpen_univ hf.contDiffOn 1))

private theorem smooth_transverseDivField {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (i : Fin 4) :
    ContDiff ℝ ∞ (transverseDivField h i) := by
  have h1 : ContDiff ℝ ∞ (fun z => h z i 0 + h z i 1) :=
    (contDiff_of_smooth_univ hh i 0).add (contDiff_of_smooth_univ hh i 1)
  have h2 : ContDiff ℝ ∞ (fun z => quad (h z) stdNullVec stdNullVec) := by
    have heq : (fun z => quad (h z) stdNullVec stdNullVec) =
        fun z => h z 0 0 + h z 0 1 + h z 1 0 + h z 1 1 := funext fun z => quad_stdNullVec (h z)
    rw [heq]
    exact (((contDiff_of_smooth_univ hh 0 0).add (contDiff_of_smooth_univ hh 0 1)).add
      (contDiff_of_smooth_univ hh 1 0)).add (contDiff_of_smooth_univ hh 1 1)
  exact (smooth_nullDeriv h1).sub
    (contDiff_const.mul (contDiffOn_univ.1 (smooth_pd isOpen_univ h2.contDiffOn i)))

private theorem smooth_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h) :
    Smooth Set.univ (pullbackPerturbation g h) := by
  let Λ := (sl2c_to_lorentz g.2).val
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => Λ *ᵥ z + g.1) :=
    (Matrix.mulVecLin Λ).toContinuousLinearMap.contDiff.add contDiff_const
  intro a b
  have heq : (fun z => pullbackPerturbation g h z a b) =
      fun z => ∑ α : Fin 4, ∑ β : Fin 4, Λ α a * Λ β b * h (Λ *ᵥ z + g.1) α β := by
    ext z
    simp only [pullbackPerturbation, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [heq]
  exact (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
    contDiff_const.mul ((contDiff_of_smooth_univ hh α β).comp haff)).contDiffOn

private theorem symm_pullbackPerturbation (g : PoincareCover)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hsymm : ∀ x, (h x)ᵀ = h x) (x : Fin 4 → ℝ) :
    (pullbackPerturbation g h x)ᵀ = pullbackPerturbation g h x := by
  simp only [pullbackPerturbation, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsymm _, Matrix.mul_assoc]

private theorem norm_fin2_sq_le (y : Fin 2 → ℝ) : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  have hle : ‖y‖ ≤ max |y 0| |y 1| :=
    (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).2 fun i => by
      fin_cases i
      · simp [Real.norm_eq_abs]
      · simp [Real.norm_eq_abs]
  have hsq : ‖y‖ ^ 2 ≤ (max |y 0| |y 1|) ^ 2 := by nlinarith [norm_nonneg y]
  rcases max_cases |y 0| |y 1| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at hsq
  · rw [sq_abs] at hsq; linarith [sq_nonneg (y 1)]
  · rw [sq_abs] at hsq; linarith [sq_nonneg (y 0)]

private theorem integrable_inv_one_add_norm_cube :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + ‖y‖) ^ 3) := by
  have h := integrable_one_add_norm (E := Fin 2 → ℝ) (μ := volume) (r := 3) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    one_div]

private theorem integrable_inv_one_add_sq_sq :
    Integrable (fun y : Fin 2 → ℝ => 1 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2) := by
  have hdom : Integrable (fun y : Fin 2 → ℝ => (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (E := Fin 2 → ℝ) (μ := volume) (r := 4) (by simp; norm_num)
  have hcont : Continuous (fun y : Fin 2 → ℝ => 1 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2) :=
    continuous_const.div
      (((continuous_const.add ((continuous_apply (0 : Fin 2)).pow 2)).add
        ((continuous_apply (1 : Fin 2)).pow 2)).pow 2)
      (fun y => pow_ne_zero 2
        (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)] : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2).ne')
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  have hnorm : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
  have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h2 : 1 + ‖y‖ ^ 2 ≤ 1 + y 0 ^ 2 + y 1 ^ 2 := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hrpow : (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ) / 2) = 1 / (1 + ‖y‖ ^ 2) ^ 2 := by
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le,
      Real.rpow_natCast, one_div]
  rw [hrpow]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private theorem tendsto_norm_mul_inv_one_add_sq :
    Tendsto (fun y : Fin 2 → ℝ => ‖y‖ * (1 / (1 + ‖y‖) ^ 2)) (cocompact (Fin 2 → ℝ)) (𝓝 0) := by
  have hnorm : Tendsto (fun y : Fin 2 → ℝ => ‖y‖) (cocompact (Fin 2 → ℝ)) atTop :=
    tendsto_norm_cocompact_atTop
  have hinv : Tendsto (fun y : Fin 2 → ℝ => (1 + ‖y‖)⁻¹) (cocompact (Fin 2 → ℝ)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hnorm)
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) hinv
  have hpos : 0 < 1 + ‖y‖ := by positivity
  rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hpos)]
  have : (1 + ‖y‖)⁻¹ * (1 + ‖y‖) ^ 2 = 1 + ‖y‖ := by field_simp
  linarith

private def inducedAreaDensityDeriv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ε : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ((h x 2 2 + h x 3 3) + 2 * ε * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2)) /
    (2 * Real.sqrt (inducedPlaneMetric h ε x).det)

private theorem hasDerivAt_inducedAreaDensity_at (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) {ε : ℝ} (hdet : 0 < (inducedPlaneMetric h ε x).det) :
    HasDerivAt (fun t => inducedAreaDensity h t x) (inducedAreaDensityDeriv h ε x) ε := by
  unfold inducedAreaDensityDeriv
  have hpoly : ∀ t : ℝ, (inducedPlaneMetric h t x).det =
      1 + t * (h x 2 2 + h x 3 3) + t ^ 2 * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2) := fun t => by
    simp only [inducedPlaneMetric, perturbedMetric, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.natAdd, minkowskiMat, minkowskiDiag]
    norm_num
    ring
  have hd_det : HasDerivAt (fun t => (inducedPlaneMetric h t x).det)
      ((h x 2 2 + h x 3 3) + 2 * ε * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2)) ε := by
    have heq : (fun t => (inducedPlaneMetric h t x).det) =
        fun t => 1 + t * (h x 2 2 + h x 3 3) + t ^ 2 * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2) :=
      funext hpoly
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t * (h x 2 2 + h x 3 3)) (h x 2 2 + h x 3 3) ε := by
      simpa using (hasDerivAt_id ε).mul_const (h x 2 2 + h x 3 3)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2))
        (2 * ε * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2)) ε := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 ε).mul_const (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2))
    simpa [zero_add] using ((hasDerivAt_const ε (1 : ℝ)).fun_add h1).fun_add h2
  have hsqrt := (Real.hasDerivAt_sqrt hdet.ne').comp ε hd_det
  have hderiv_eq : 1 / (2 * Real.sqrt (inducedPlaneMetric h ε x).det) *
      ((h x 2 2 + h x 3 3) + 2 * ε * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2)) =
      ((h x 2 2 + h x 3 3) + 2 * ε * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2)) /
        (2 * Real.sqrt (inducedPlaneMetric h ε x).det) := by ring
  rw [hderiv_eq] at hsqrt
  exact hsqrt

private theorem det_lower_bound_of_entry_bound {a b c d M ε : ℝ} (hM : 1 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (hd : |d| ≤ M)
    (hε : |ε| < 1 / (8 * M ^ 2)) :
    1 / 2 ≤ 1 + ε * (a + d) + ε ^ 2 * (a * d - b * c) := by
  have hMpos : 0 < M := by linarith
  have hεle : |ε| ≤ 1 / (8 * M ^ 2) := hε.le
  have h1 : |ε * (a + d)| ≤ 1 / 4 := by
    rw [abs_mul]
    have hsum : |a + d| ≤ 2 * M := (abs_add_le a d).trans (by linarith)
    calc |ε| * |a + d| ≤ (1 / (8 * M ^ 2)) * (2 * M) :=
          mul_le_mul hεle hsum (abs_nonneg _) (by positivity)
      _ = 1 / (4 * M) := by field_simp; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have h2 : |ε ^ 2 * (a * d - b * c)| ≤ 1 / 4 := by
    rw [abs_mul, abs_pow]
    have hq : |a * d - b * c| ≤ 2 * M ^ 2 := by
      calc |a * d - b * c| ≤ |a * d| + |b * c| := abs_sub _ _
        _ = |a| * |d| + |b| * |c| := by rw [abs_mul, abs_mul]
        _ ≤ M * M + M * M := add_le_add
            (mul_le_mul ha hd (abs_nonneg _) (by linarith))
            (mul_le_mul hb hc (abs_nonneg _) (by linarith))
        _ = 2 * M ^ 2 := by ring
    have hεsq : |ε| ^ 2 ≤ (1 / (8 * M ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hεle 2
    calc |ε| ^ 2 * |a * d - b * c| ≤ (1 / (8 * M ^ 2)) ^ 2 * (2 * M ^ 2) :=
          mul_le_mul hεsq hq (abs_nonneg _) (by positivity)
      _ = 1 / (32 * M ^ 2) := by field_simp; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]

private theorem sum4_reindex {α : Type*} [AddCommMonoid α] (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm

end PrivateHelpers

section AreaElementLinearization

theorem inducedPlaneMetric_det (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ε : ℝ) (x : Fin 4 → ℝ) :
    (inducedPlaneMetric h ε x).det =
      1 + ε * (h x 2 2 + h x 3 3) +
        ε ^ 2 * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2) := by
  simp only [inducedPlaneMetric, perturbedMetric, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.natAdd, minkowskiMat, minkowskiDiag]
  norm_num
  ring

theorem hasDerivAt_inducedAreaDensity (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    HasDerivAt (fun ε => inducedAreaDensity h ε x)
      ((1 / 2) * (h x 2 2 + h x 3 3)) 0 := by
  have hdet0 : (inducedPlaneMetric h 0 x).det = 1 := by
    rw [inducedPlaneMetric_det]; ring
  have hd := hasDerivAt_inducedAreaDensity_at h x (ε := 0) (by rw [hdet0]; norm_num)
  unfold inducedAreaDensityDeriv at hd
  rw [hdet0, Real.sqrt_one] at hd
  convert hd using 1
  ring

theorem inducedAreaDensity_isLittleO (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    (fun ε => inducedAreaDensity h ε x - (1 + (1 / 2) * ε * (h x 2 2 + h x 3 3)))
      =o[𝓝 (0 : ℝ)] id := by
  have h0 : inducedAreaDensity h 0 x = 1 := by
    simp [inducedAreaDensity, inducedPlaneMetric_det]
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.1 (hasDerivAt_inducedAreaDensity h x)
  refine ho.congr (fun ε => ?_) (fun _ => rfl)
  simp only [zero_add, h0, smul_eq_mul]
  ring

theorem poincareInducedPlaneMetric_eq_pullback
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (g : PoincareCover)
    (ε s : ℝ) (y : Fin 2 → ℝ) :
    poincareInducedPlaneMetric h g ε s y =
      inducedPlaneMetric (pullbackPerturbation g h) ε (stdEdgeParam s y) := by
  ext i j
  let Λ := (sl2c_to_lorentz g.2).val
  have hη : Λᵀ * minkowskiMat * Λ = minkowskiMat := by
    rw [minkowskiMat_eq_minkowskiMetric]
    exact (sl2c_to_lorentz g.2).property.1
  change quad (perturbedMetric h ε (poincareEdgeParam g s y))
      (Λ *ᵥ Pi.single (Fin.natAdd 2 i) 1) (Λ *ᵥ Pi.single (Fin.natAdd 2 j) 1) =
    perturbedMetric (pullbackPerturbation g h) ε (stdEdgeParam s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  rw [← quad_congr Λ,
    ← quad_single (perturbedMetric (pullbackPerturbation g h) ε (stdEdgeParam s y))]
  congr 1
  simp only [perturbedMetric, pullbackPerturbation, poincareEdgeParam, lorentzAction, Λ,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hη]

theorem hasDerivAt_compactRegionArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hcont : ∀ i j : Fin 2,
      Continuous (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)))
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    HasDerivAt (fun ε => ∫ y in K, inducedAreaDensity h ε (edgePoint x₀ s y))
      ((1 / 2) * ∫ y in K, (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)) 0 := by
  have hbdd_ij : ∀ i j : Fin 2, ∃ M : ℝ, ∀ y ∈ K,
      |h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)| ≤ M := fun i j => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont i j).continuousOn
    exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  obtain ⟨M00, hM00⟩ := hbdd_ij 0 0
  obtain ⟨M01, hM01⟩ := hbdd_ij 0 1
  obtain ⟨M10, hM10⟩ := hbdd_ij 1 0
  obtain ⟨M11, hM11⟩ := hbdd_ij 1 1
  let M : ℝ := max 1 (max (max M00 M01) (max M10 M11))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_all : ∀ y ∈ K,
      |h (edgePoint x₀ s y) 2 2| ≤ M ∧ |h (edgePoint x₀ s y) 2 3| ≤ M ∧
      |h (edgePoint x₀ s y) 3 2| ≤ M ∧ |h (edgePoint x₀ s y) 3 3| ≤ M := fun y hy =>
    ⟨(hM00 y hy).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
     (hM01 y hy).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
     (hM10 y hy).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
     (hM11 y hy).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  let δ : ℝ := 1 / (8 * M ^ 2)
  have hδ : 0 < δ := by positivity
  have hdet_ge : ∀ y ∈ K, ∀ ε ∈ Ioo (-δ) δ,
      1 / 2 ≤ (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := fun y hy ε hε => by
    rw [inducedPlaneMetric_det]
    obtain ⟨h00, h01, h10, h11⟩ := hM_all y hy
    exact det_lower_bound_of_entry_bound hM1 h00 h01 h10 h11 (abs_lt.2 hε)
  have hcont_det : ∀ ε : ℝ, Continuous (fun y : Fin 2 → ℝ =>
      inducedAreaDensity h ε (edgePoint x₀ s y)) := fun ε => by
    have heq : (fun y : Fin 2 → ℝ => inducedAreaDensity h ε (edgePoint x₀ s y)) =
        fun y => Real.sqrt (1 + ε * (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
          ε ^ 2 * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)) :=
      funext fun y => by rw [inducedAreaDensity, inducedPlaneMetric_det]
    rw [heq]
    have c00 := hcont 0 0
    have c01 := hcont 0 1
    have c10 := hcont 1 0
    have c11 := hcont 1 1
    exact Real.continuous_sqrt.comp ((continuous_const.add
      (continuous_const.mul (c00.add c11))).add
      (continuous_const.mul ((c00.mul c11).sub (c01.mul c10))))
  have hcont_t : Continuous (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) := (hcont 0 0).add (hcont 1 1)
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun ε y =>
    ((h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
      2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
        h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)) /
      (2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det)
  have hbound_int : Integrable (fun _ : Fin 2 → ℝ => 4 * M) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (s := Ioo (-δ) δ)
    (F := fun ε y => inducedAreaDensity h ε (edgePoint x₀ s y)) (F' := F')
    (bound := fun _ => 4 * M)
    (Ioo_mem_nhds (by linarith) hδ)
    (Eventually.of_forall fun ε => (hcont_det ε).aestronglyMeasurable)
    ((hcont_det 0).continuousOn.integrableOn_compact hK)
    (by
      have h0 : F' 0 = fun y => (1 / 2) * (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) := by
        ext y
        simp only [F', inducedPlaneMetric_det, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
          Real.sqrt_one]
        ring
      rw [h0]
      exact (continuous_const.mul hcont_t).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy ε hε
      obtain ⟨h00, h01, h10, h11⟩ := hM_all y hy
      have hd := hdet_ge y hy ε hε
      have hsqrt_ge : 1 ≤ 2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := by
        have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg (inducedPlaneMetric h ε (edgePoint x₀ s y)).det]
      have hden_pos : 0 < 2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := by
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      have hnum : |(h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
          2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)| ≤ 4 * M := by
        have ht : |h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3| ≤ 2 * M :=
          (abs_add_le _ _).trans (by linarith)
        have hq : |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2| ≤ 2 * M ^ 2 := by
          calc _ ≤ |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3| +
                |h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2| := abs_sub _ _
            _ = |h (edgePoint x₀ s y) 2 2| * |h (edgePoint x₀ s y) 3 3| +
                |h (edgePoint x₀ s y) 2 3| * |h (edgePoint x₀ s y) 3 2| := by rw [abs_mul, abs_mul]
            _ ≤ M * M + M * M := add_le_add
                (mul_le_mul h00 h11 (abs_nonneg _) (by linarith))
                (mul_le_mul h01 h10 (abs_nonneg _) (by linarith))
            _ = 2 * M ^ 2 := by ring
        have h2ε : |2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)| ≤ 2 * M := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hεlt : |ε| ≤ 1 / (8 * M ^ 2) := (abs_lt.2 hε).le
          calc 2 * |ε| * |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
                h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2|
              ≤ 2 * (1 / (8 * M ^ 2)) * (2 * M ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hεlt (by norm_num)) hq (abs_nonneg _)
                  (by positivity)
            _ = 1 / 2 := by field_simp; ring
            _ ≤ 2 * M := by linarith
        exact (abs_add_le _ _).trans (by linarith)
      exact (div_le_self (abs_nonneg _) hsqrt_ge).trans hnum)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy ε hε
      exact hasDerivAt_inducedAreaDensity_at h (edgePoint x₀ s y) (by linarith [hdet_ge y hy ε hε]))
  have hval : ∫ y in K, F' 0 y =
      (1 / 2) * ∫ y in K, (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F', inducedPlaneMetric_det, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
      Real.sqrt_one]
    ring
  rw [← hval]
  exact hmain.2

theorem hasDerivAt_excessPlaneArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hbdd : ∃ M : ℝ, ∀ (y : Fin 2 → ℝ) (i j : Fin 2),
      |h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)| ≤ M)
    (hint : ∀ i j : Fin 2,
      Integrable (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j))) :
    HasDerivAt
      (fun ε => ∫ y : Fin 2 → ℝ, (inducedAreaDensity h ε (edgePoint x₀ s y) - 1))
      (firstOrderArea h x₀ s) 0 := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_all : ∀ y : Fin 2 → ℝ,
      |h (edgePoint x₀ s y) 2 2| ≤ M ∧ |h (edgePoint x₀ s y) 2 3| ≤ M ∧
      |h (edgePoint x₀ s y) 3 2| ≤ M ∧ |h (edgePoint x₀ s y) 3 3| ≤ M := fun y =>
    ⟨(hM₀ y 0 0).trans (le_max_right _ _), (hM₀ y 0 1).trans (le_max_right _ _),
     (hM₀ y 1 0).trans (le_max_right _ _), (hM₀ y 1 1).trans (le_max_right _ _)⟩
  let δ : ℝ := 1 / (8 * M ^ 2)
  have hδ : 0 < δ := by positivity
  have hdet_ge : ∀ y : Fin 2 → ℝ, ∀ ε ∈ Ioo (-δ) δ,
      1 / 2 ≤ (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := fun y ε hε => by
    rw [inducedPlaneMetric_det]
    obtain ⟨h00, h01, h10, h11⟩ := hM_all y
    exact det_lower_bound_of_entry_bound hM1 h00 h01 h10 h11 (abs_lt.2 hε)
  have hm00 : AEStronglyMeasurable (fun y => h (edgePoint x₀ s y) 2 2) volume :=
    (hint 0 0).aestronglyMeasurable
  have hm01 : AEStronglyMeasurable (fun y => h (edgePoint x₀ s y) 2 3) volume :=
    (hint 0 1).aestronglyMeasurable
  have hm10 : AEStronglyMeasurable (fun y => h (edgePoint x₀ s y) 3 2) volume :=
    (hint 1 0).aestronglyMeasurable
  have hm11 : AEStronglyMeasurable (fun y => h (edgePoint x₀ s y) 3 3) volume :=
    (hint 1 1).aestronglyMeasurable
  have hm_F : ∀ ε : ℝ, AEStronglyMeasurable
      (fun y : Fin 2 → ℝ => inducedAreaDensity h ε (edgePoint x₀ s y) - 1) volume := fun ε => by
    have heq : (fun y : Fin 2 → ℝ => inducedAreaDensity h ε (edgePoint x₀ s y) - 1) =
        fun y => Real.sqrt (1 + ε * (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
          ε ^ 2 * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)) - 1 :=
      funext fun y => by rw [inducedAreaDensity, inducedPlaneMetric_det]
    rw [heq]
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.add
        ((hm00.add hm11).const_mul ε)).add
        (((hm00.mul hm11).sub (hm01.mul hm10)).const_mul (ε ^ 2)))).sub
      aestronglyMeasurable_const
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun ε y =>
    ((h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
      2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
        h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)) /
      (2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det)
  let bound : (Fin 2 → ℝ) → ℝ := fun y =>
    2 * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 3 3| + |h (edgePoint x₀ s y) 2 3|)
  have hbound_int : Integrable bound volume :=
    (((hint 0 0).abs.add (hint 1 1).abs).add (hint 0 1).abs).const_mul 2
  have hint0 : Integrable (fun y : Fin 2 → ℝ => inducedAreaDensity h 0 (edgePoint x₀ s y) - 1) volume := by
    have hzero : (fun y : Fin 2 → ℝ => inducedAreaDensity h 0 (edgePoint x₀ s y) - 1) = fun _ => 0 := by
      ext y; simp [inducedAreaDensity, inducedPlaneMetric_det]
    rw [hzero]
    exact integrable_zero _ _ _
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Ioo (-δ) δ)
    (F := fun ε y => inducedAreaDensity h ε (edgePoint x₀ s y) - 1) (F' := F')
    (bound := bound)
    (Ioo_mem_nhds (by linarith) hδ)
    (Eventually.of_forall hm_F)
    hint0
    (by
      have h0 : F' 0 = fun y => (1 / 2) * (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) := by
        ext y
        simp only [F', inducedPlaneMetric_det, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
          Real.sqrt_one]
        ring
      rw [h0]
      exact (hm00.add hm11).const_mul (1 / 2))
    (Eventually.of_forall fun y ε hε => by
      obtain ⟨-, -, h10, h11⟩ := hM_all y
      have hd := hdet_ge y ε hε
      have hsqrt_ge : 1 ≤ 2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := by
        have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg (inducedPlaneMetric h ε (edgePoint x₀ s y)).det]
      have hden_pos : 0 < 2 * Real.sqrt (inducedPlaneMetric h ε (edgePoint x₀ s y)).det := by
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      have h2εM : 2 * |ε| * M ≤ 1 := by
        have hεle : |ε| ≤ 1 / (8 * M ^ 2) := (abs_lt.2 hε).le
        calc 2 * |ε| * M ≤ 2 * (1 / (8 * M ^ 2)) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεle (by norm_num)) (by linarith)
          _ = 1 / (4 * M) := by field_simp; ring
          _ ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith
      have hq : |2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
          h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)| ≤
          |h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsub : |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2| ≤
            M * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|) := by
          calc _ ≤ |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3| +
                |h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2| := abs_sub _ _
            _ = |h (edgePoint x₀ s y) 2 2| * |h (edgePoint x₀ s y) 3 3| +
                |h (edgePoint x₀ s y) 2 3| * |h (edgePoint x₀ s y) 3 2| := by rw [abs_mul, abs_mul]
            _ ≤ |h (edgePoint x₀ s y) 2 2| * M + |h (edgePoint x₀ s y) 2 3| * M :=
                add_le_add (mul_le_mul_of_nonneg_left h11 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left h10 (abs_nonneg _))
            _ = M * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|) := by ring
        calc 2 * |ε| * |h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
              h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2|
            ≤ 2 * |ε| * (M * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|)) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (2 * |ε| * M) * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|) := by ring
          _ ≤ 1 * (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|) :=
              mul_le_mul_of_nonneg_right h2εM (by positivity)
          _ = |h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3| := one_mul _
      have hnum : |(h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
          2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
            h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)| ≤ bound y := by
        have ht : |h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3| ≤
            |h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 3 3| := abs_add_le _ _
        calc _ ≤ |h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3| +
              |2 * ε * (h (edgePoint x₀ s y) 2 2 * h (edgePoint x₀ s y) 3 3 -
                h (edgePoint x₀ s y) 2 3 * h (edgePoint x₀ s y) 3 2)| := abs_add_le _ _
          _ ≤ (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 3 3|) +
              (|h (edgePoint x₀ s y) 2 2| + |h (edgePoint x₀ s y) 2 3|) := add_le_add ht hq
          _ ≤ bound y := by
              dsimp only [bound]
              linarith [abs_nonneg (h (edgePoint x₀ s y) 3 3), abs_nonneg (h (edgePoint x₀ s y) 2 3)]
      exact (div_le_self (abs_nonneg _) hsqrt_ge).trans hnum)
    hbound_int
    (Eventually.of_forall fun y ε hε =>
      (hasDerivAt_inducedAreaDensity_at h (edgePoint x₀ s y) (by linarith [hdet_ge y ε hε])).sub_const 1)
  have hval : ∫ y : Fin 2 → ℝ, F' 0 y = firstOrderArea h x₀ s := by
    rw [firstOrderArea, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [F', inducedPlaneMetric_det, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
      Real.sqrt_one]
    ring
  rw [← hval]
  exact hmain.2

theorem excessPlaneArea_isLittleO
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hbdd : ∃ M : ℝ, ∀ (y : Fin 2 → ℝ) (i j : Fin 2),
      |h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)| ≤ M)
    (hint : ∀ i j : Fin 2,
      Integrable (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j))) :
    (fun ε => (∫ y : Fin 2 → ℝ, (inducedAreaDensity h ε (edgePoint x₀ s y) - 1)) -
      ε * firstOrderArea h x₀ s) =o[𝓝 (0 : ℝ)] id := by
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.1 (hasDerivAt_excessPlaneArea hbdd hint)
  have h0 : ∫ y : Fin 2 → ℝ, (inducedAreaDensity h 0 (edgePoint x₀ s y) - 1) = 0 := by
    have : (fun y : Fin 2 → ℝ => inducedAreaDensity h 0 (edgePoint x₀ s y) - 1) = fun _ => 0 := by
      ext y; simp [inducedAreaDensity, inducedPlaneMetric_det]
    rw [this, integral_zero]
  refine ho.congr (fun ε => ?_) (fun _ => rfl)
  simp only [zero_add, h0, sub_zero, smul_eq_mul]

end AreaElementLinearization

section LinearizedRicciAreaIdentity

theorem linRicci_null_eq_transverse_div_sub_area
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x) (x : Fin 4 → ℝ) :
    quad (linRicciMatrix h x) stdNullVec stdNullVec =
      pd 2 (transverseDivField h 2) x + pd 3 (transverseDivField h 3) x -
        (1 / 2) * nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) x := by
  have hsymm_eq : ∀ u v : Fin 4, (fun z => h z u v) = fun z => h z v u := fun u v =>
    funext fun z => congrFun (congrFun (hsymm z) v) u
  have hcomm : ∀ (a b u v : Fin 4),
      pd a (pd b (fun z => h z u v)) x = pd b (pd a (fun z => h z u v)) x := fun a b u v =>
    pd_comm isOpen_univ (hh u v) (mem_univ x) a b
  have hdiff2 : ∀ (a u v : Fin 4), DifferentiableAt ℝ (pd a (fun z => h z u v)) x := fun a u v =>
    differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh u v) a) (mem_univ x)
  have hric : ∀ b d : Fin 4, linRicci h b d x =
      1 / 2 * ∑ a : Fin 4, minkowskiMat a a *
        (pd a (pd b (fun z => h z d a)) x - pd a (pd a (fun z => h z d b)) x -
          pd d (pd b (fun z => h z a a)) x + pd d (pd a (fun z => h z a b)) x) := fun b d => by
    unfold linRicci
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [linRiemann_formula isOpen_univ hh (mem_univ x) a b a d]
    ring
  have hV : ∀ i : Fin 4, pd i (transverseDivField h i) x =
      pd i (pd 0 (fun z => h z i 0)) x + pd i (pd 1 (fun z => h z i 0)) x +
      pd i (pd 0 (fun z => h z i 1)) x + pd i (pd 1 (fun z => h z i 1)) x -
      1 / 2 * (pd i (pd i (fun z => h z 0 0)) x + pd i (pd i (fun z => h z 0 1)) x +
        pd i (pd i (fun z => h z 1 0)) x + pd i (pd i (fun z => h z 1 1)) x) := fun i => by
    have hfun : transverseDivField h i = fun z =>
        (pd 0 (fun w => h w i 0) z + pd 0 (fun w => h w i 1) z +
          (pd 1 (fun w => h w i 0) z + pd 1 (fun w => h w i 1) z)) -
        1 / 2 * (pd i (fun w => h w 0 0) z + pd i (fun w => h w 0 1) z +
          pd i (fun w => h w 1 0) z + pd i (fun w => h w 1 1) z) := by
      ext z
      unfold transverseDivField nullDeriv
      have d0 := hh.apply_differentiableAt isOpen_univ (mem_univ z)
      have hq : (fun w => quad (h w) stdNullVec stdNullVec) =
          fun w => h w 0 0 + h w 0 1 + h w 1 0 + h w 1 1 := funext fun w => quad_stdNullVec (h w)
      rw [hq, pd_add (d0 i 0) (d0 i 1) 0, pd_add (d0 i 0) (d0 i 1) 1,
        pd_add (((d0 0 0).fun_add (d0 0 1)).fun_add (d0 1 0)) (d0 1 1) i,
        pd_add ((d0 0 0).fun_add (d0 0 1)) (d0 1 0) i,
        pd_add (d0 0 0) (d0 0 1) i]
    rw [hfun]
    have d2 := hdiff2
    rw [pd_sub (((d2 0 i 0).fun_add (d2 0 i 1)).fun_add ((d2 1 i 0).fun_add (d2 1 i 1)))
          ((((d2 i 0 0).fun_add (d2 i 0 1)).fun_add (d2 i 1 0)).fun_add (d2 i 1 1) |>.const_mul (1 / 2)),
      pd_add ((d2 0 i 0).fun_add (d2 0 i 1)) ((d2 1 i 0).fun_add (d2 1 i 1)),
      pd_add (d2 0 i 0) (d2 0 i 1), pd_add (d2 1 i 0) (d2 1 i 1),
      pd_const_mul (1 / 2) ((((d2 i 0 0).fun_add (d2 i 0 1)).fun_add (d2 i 1 0)).fun_add (d2 i 1 1)),
      pd_add (((d2 i 0 0).fun_add (d2 i 0 1)).fun_add (d2 i 1 0)) (d2 i 1 1),
      pd_add ((d2 i 0 0).fun_add (d2 i 0 1)) (d2 i 1 0),
      pd_add (d2 i 0 0) (d2 i 0 1)]
    ring
  have hA : nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) x =
      pd 0 (pd 0 (fun z => h z 2 2)) x + pd 0 (pd 0 (fun z => h z 3 3)) x +
      2 * pd 0 (pd 1 (fun z => h z 2 2)) x + 2 * pd 0 (pd 1 (fun z => h z 3 3)) x +
      pd 1 (pd 1 (fun z => h z 2 2)) x + pd 1 (pd 1 (fun z => h z 3 3)) x := by
    have h1 : nullDeriv (fun z => h z 2 2 + h z 3 3) = fun z =>
        pd 0 (fun w => h w 2 2) z + pd 0 (fun w => h w 3 3) z +
        (pd 1 (fun w => h w 2 2) z + pd 1 (fun w => h w 3 3) z) := by
      ext z
      unfold nullDeriv
      have d0 := hh.apply_differentiableAt isOpen_univ (mem_univ z)
      rw [pd_add (d0 2 2) (d0 3 3) 0, pd_add (d0 2 2) (d0 3 3) 1]
    change pd 0 (nullDeriv (fun z => h z 2 2 + h z 3 3)) x +
      pd 1 (nullDeriv (fun z => h z 2 2 + h z 3 3)) x = _
    rw [h1]
    have d2 := hdiff2
    rw [pd_add ((d2 0 2 2).fun_add (d2 0 3 3)) ((d2 1 2 2).fun_add (d2 1 3 3)) 0,
      pd_add (d2 0 2 2) (d2 0 3 3) 0, pd_add (d2 1 2 2) (d2 1 3 3) 0,
      pd_add ((d2 0 2 2).fun_add (d2 0 3 3)) ((d2 1 2 2).fun_add (d2 1 3 3)) 1,
      pd_add (d2 0 2 2) (d2 0 3 3) 1, pd_add (d2 1 2 2) (d2 1 3 3) 1,
      hcomm 1 0 2 2, hcomm 1 0 3 3]
    ring
  rw [quad_stdNullVec]
  simp only [linRicciMatrix, Matrix.of_apply, hric, Fin.sum_univ_four, minkowskiMat,
    minkowskiDiag, hV, hA]
  norm_num
  rw [hsymm_eq 1 0, hsymm_eq 0 2, hsymm_eq 1 2, hsymm_eq 0 3, hsymm_eq 1 3]
  simp only [hcomm 1 0 0 1, hcomm 2 0 2 0, hcomm 2 1 2 0, hcomm 2 0 2 1, hcomm 2 1 2 1,
    hcomm 3 0 3 0, hcomm 3 1 3 0, hcomm 3 0 3 1, hcomm 3 1 3 1, hcomm 1 0 2 2, hcomm 1 0 3 3]
  ring

theorem integral_plane_div_eq_zero_of_littleO
    {V₀ V₁ : (Fin 2 → ℝ) → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : ContDiff ℝ 1 V₁)
    (hint : Integrable (fun y : Fin 2 → ℝ => pd 0 V₀ y + pd 1 V₁ y))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ => ‖y‖ * (|V₀ y| + |V₁ y|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ, (pd 0 V₀ y + pd 1 V₁ y) = 0 := by
  let g : (Fin 2 → ℝ) → ℝ := fun y => pd 0 V₀ y + pd 1 V₁ y
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let B : ℕ → Set (Fin 2 → ℝ) := fun n => Set.pi Set.univ fun _ : Fin 2 => Ioc (-R n) (R n)
  have hBmeas : ∀ n : ℕ, MeasurableSet (B n) := fun n =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hlim_int : Tendsto (fun n : ℕ => ∫ y in B n, g y) atTop (𝓝 (∫ y : Fin 2 → ℝ, g y)) := by
    have heq : (fun n : ℕ => ∫ y in B n, g y) = fun n => ∫ y : Fin 2 → ℝ, (B n).indicator g y :=
      funext fun n => (integral_indicator (hBmeas n)).symm
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖g y‖)
      (fun n => hint.aestronglyMeasurable.indicator (hBmeas n)) hint.norm
      (fun n => Eventually.of_forall fun y => norm_indicator_le_norm_self g y)
      (Eventually.of_forall fun y => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hmem : y ∈ B n := by
      intro i _
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      have hR : ‖y‖ < R n := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      exact ⟨by linarith [(abs_le.1 hi).1], by linarith [(abs_le.1 hi).2]⟩
    exact indicator_of_mem hmem g
  have hpd0_cont : Continuous (pd 0 V₀) :=
    (hV₀.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpd1_cont : Continuous (pd 1 V₁) :=
    (hV₁.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbox_eq : ∀ n : ℕ,
      ∫ y in B n, g y =
        (∫ t in (-R n)..(R n), (V₀ ![R n, t] - V₀ ![-R n, t])) +
        (∫ t in (-R n)..(R n), (V₁ ![t, R n] - V₁ ![t, -R n])) := by
    intro n
    have hRpos : 0 < R n := by positivity
    have hRle : -R n ≤ R n := by linarith
    let e := MeasurableEquiv.finTwoArrow (α := ℝ)
    have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
    let Q : Set (ℝ × ℝ) := Ioc (-R n) (R n) ×ˢ Ioc (-R n) (R n)
    have hpre : e ⁻¹' Q = B n := by
      ext y
      simp only [e, Q, B, mem_preimage, mem_prod, mem_univ_pi, MeasurableEquiv.finTwoArrow_apply]
      constructor
      · intro h i; fin_cases i
        · exact h.1
        · exact h.2
      · intro h; exact ⟨h 0, h 1⟩
    have hpull : ∀ f : (Fin 2 → ℝ) → ℝ,
        ∫ y in B n, f y = ∫ p in Q, f ![p.1, p.2] := fun f => by
      have h1 : ∫ p in Q, f ![p.1, p.2] = ∫ p : ℝ × ℝ, Q.indicator (fun p => f ![p.1, p.2]) p :=
        (integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)).symm
      rw [h1, ← hmp.map_eq, integral_map_equiv]
      rw [← integral_indicator (hBmeas n)]
      congr 1; ext y
      by_cases hy : y ∈ B n
      · have hye : e y ∈ Q := by rwa [← mem_preimage, hpre]
        rw [indicator_of_mem hye, indicator_of_mem hy]
        congr 1; ext i; fin_cases i <;> rfl
      · have hye : e y ∉ Q := by rwa [← mem_preimage, hpre]
        rw [indicator_of_notMem hye, indicator_of_notMem hy]
    have hpair_cont : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
      continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
    have hint0Q : IntegrableOn (fun p : ℝ × ℝ => pd 0 V₀ ![p.1, p.2]) Q volume :=
      ((hpd0_cont.comp hpair_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hint1Q : IntegrableOn (fun p : ℝ × ℝ => pd 1 V₁ ![p.1, p.2]) Q volume :=
      ((hpd1_cont.comp hpair_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [hpull g]
    have hsplit : ∫ p in Q, (pd 0 V₀ ![p.1, p.2] + pd 1 V₁ ![p.1, p.2]) =
        (∫ p in Q, pd 0 V₀ ![p.1, p.2]) + (∫ p in Q, pd 1 V₁ ![p.1, p.2]) :=
      integral_add hint0Q hint1Q
    rw [show (fun p : ℝ × ℝ => g ![p.1, p.2]) =
        fun p => pd 0 V₀ ![p.1, p.2] + pd 1 V₁ ![p.1, p.2] from rfl, hsplit]
    congr 1
    · dsimp only [Q]
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← setIntegral_prod_swap, setIntegral_prod _ (by
          rw [← Measure.volume_eq_prod]
          exact ((hpd0_cont.comp (continuous_pi fun i => by
              fin_cases i
              · exact continuous_snd
              · exact continuous_fst)).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
      rw [← intervalIntegral.integral_of_le hRle]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← intervalIntegral.integral_of_le hRle]
      have hcline : Continuous (fun s : ℝ => (![s, t] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_id
          · exact continuous_const
      change ∫ x in -R n..R n, pd 0 V₀ ![x, t] = V₀ ![R n, t] - V₀ ![-R n, t]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => V₀ ![s, t]) (f' := fun s => pd 0 V₀ ![s, t]) (fun s _ => ?_)
        ((hpd0_cont.comp hcline).intervalIntegrable _ _)
      have hline : HasDerivAt (fun u : ℝ => (![u, t] : Fin 2 → ℝ)) (Pi.single (0 : Fin 2) 1) s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using hasDerivAt_id' s
        · simpa using hasDerivAt_const s t
      exact (hV₀.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
    · dsimp only [Q]
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        setIntegral_prod _ hint1Q]
      rw [← intervalIntegral.integral_of_le hRle]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← intervalIntegral.integral_of_le hRle]
      have hcline : Continuous (fun s : ℝ => (![t, s] : Fin 2 → ℝ)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact continuous_id
      change ∫ x in -R n..R n, pd 1 V₁ ![t, x] = V₁ ![t, R n] - V₁ ![t, -R n]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => V₁ ![t, s]) (f' := fun s => pd 1 V₁ ![t, s]) (fun s _ => ?_)
        ((hpd1_cont.comp hcline).intervalIntegrable _ _)
      have hline : HasDerivAt (fun u : ℝ => (![t, u] : Fin 2 → ℝ)) (Pi.single (1 : Fin 2) 1) s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using hasDerivAt_const s t
        · simpa using hasDerivAt_id' s
      exact (hV₁.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
  have hlim_zero : Tendsto (fun n : ℕ => ∫ y in B n, g y) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε8 : (0 : ℝ) < ε / 8 := by linarith
    have hmem : {y : Fin 2 → ℝ | ‖y‖ * (|V₀ y| + |V₁ y|) < ε / 8} ∈ cocompact (Fin 2 → ℝ) :=
      hdecay (Iio_mem_nhds hε8)
    rw [hasBasis_cocompact.mem_iff] at hmem
    obtain ⟨K, hKcomp, hKsub⟩ := hmem
    obtain ⟨M, hM⟩ := hKcomp.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 M)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, hbox_eq n]
    have hRpos : 0 < R n := by positivity
    have hRgt : M < R n := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have h2 : M ≤ max 0 M := le_max_right _ _
      linarith
    have hnorm_side : ∀ (t : ℝ), |t| ≤ R n →
        R n ≤ ‖(![R n, t] : Fin 2 → ℝ)‖ ∧ R n ≤ ‖(![-R n, t] : Fin 2 → ℝ)‖ ∧
        R n ≤ ‖(![t, R n] : Fin 2 → ℝ)‖ ∧ R n ≤ ‖(![t, -R n] : Fin 2 → ℝ)‖ := fun t _ =>
      ⟨by simpa [Real.norm_eq_abs, abs_of_pos hRpos] using
            norm_le_pi_norm (![R n, t] : Fin 2 → ℝ) 0,
       by simpa [Real.norm_eq_abs, abs_neg, abs_of_pos hRpos] using
            norm_le_pi_norm (![-R n, t] : Fin 2 → ℝ) 0,
       by simpa [Real.norm_eq_abs, abs_of_pos hRpos] using
            norm_le_pi_norm (![t, R n] : Fin 2 → ℝ) 1,
       by simpa [Real.norm_eq_abs, abs_neg, abs_of_pos hRpos] using
            norm_le_pi_norm (![t, -R n] : Fin 2 → ℝ) 1⟩
    have hbd_strict : ∀ y : Fin 2 → ℝ, R n ≤ ‖y‖ → |V₀ y| + |V₁ y| < (ε / 8) / R n := fun y hy => by
      have hyK : y ∉ K := fun hmemK => by
        have hle := mem_closedBall_zero_iff.1 (hM hmemK)
        linarith
      have hlt : ‖y‖ * (|V₀ y| + |V₁ y|) < ε / 8 := hKsub hyK
      have h1 : R n * (|V₀ y| + |V₁ y|) ≤ ‖y‖ * (|V₀ y| + |V₁ y|) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
      rw [lt_div_iff₀ hRpos]
      linarith
    have hcompact_bd : ∃ C < (ε / 8) / R n, ∀ t ∈ Icc (-R n) (R n),
        |V₀ ![R n, t]| + |V₀ ![-R n, t]| ≤ 2 * C ∧ |V₁ ![t, R n]| + |V₁ ![t, -R n]| ≤ 2 * C := by
      let φ : ℝ → ℝ := fun t =>
        max (max (|V₀ ![R n, t]| + |V₁ ![R n, t]|) (|V₀ ![-R n, t]| + |V₁ ![-R n, t]|))
          (max (|V₀ ![t, R n]| + |V₁ ![t, R n]|) (|V₀ ![t, -R n]| + |V₁ ![t, -R n]|))
      have hφ_cont : Continuous φ := by
        have c0 := hV₀.continuous
        have c1 := hV₁.continuous
        have p1 : Continuous (fun t : ℝ => (![R n, t] : Fin 2 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_id
        have p2 : Continuous (fun t : ℝ => (![-R n, t] : Fin 2 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_id
        have p3 : Continuous (fun t : ℝ => (![t, R n] : Fin 2 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_id
            · exact continuous_const
        have p4 : Continuous (fun t : ℝ => (![t, -R n] : Fin 2 → ℝ)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_id
            · exact continuous_const
        exact ((((c0.comp p1).abs.add (c1.comp p1).abs).max
            ((c0.comp p2).abs.add (c1.comp p2).abs)).max
          (((c0.comp p3).abs.add (c1.comp p3).abs).max
            ((c0.comp p4).abs.add (c1.comp p4).abs)))
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.2 (by linarith : -R n ≤ R n)) hφ_cont.continuousOn
      refine ⟨φ t₀, ?_, fun t ht => ?_⟩
      · have htabs : |t₀| ≤ R n := abs_le.2 ht₀
        obtain ⟨hn1, hn2, hn3, hn4⟩ := hnorm_side t₀ htabs
        exact max_lt (max_lt (hbd_strict _ hn1) (hbd_strict _ hn2))
          (max_lt (hbd_strict _ hn3) (hbd_strict _ hn4))
      · have hle : φ t ≤ φ t₀ := hmax ht
        constructor
        · have h1 : |V₀ ![R n, t]| ≤ φ t :=
            (le_add_of_nonneg_right (abs_nonneg _)).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          have h2 : |V₀ ![-R n, t]| ≤ φ t :=
            (le_add_of_nonneg_right (abs_nonneg _)).trans
              ((le_max_right _ _).trans (le_max_left _ _))
          linarith
        · have h1 : |V₁ ![t, R n]| ≤ φ t :=
            (le_add_of_nonneg_left (abs_nonneg _)).trans
              ((le_max_left _ _).trans (le_max_right _ _))
          have h2 : |V₁ ![t, -R n]| ≤ φ t :=
            (le_add_of_nonneg_left (abs_nonneg _)).trans
              ((le_max_right _ _).trans (le_max_right _ _))
          linarith
    obtain ⟨C, hClt, hCbd⟩ := hcompact_bd
    have hI0' : |∫ t in (-R n)..(R n), (V₀ ![R n, t] - V₀ ![-R n, t])| ≤ 2 * C * (2 * R n) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R n) (b := R n)
        (C := 2 * C) (f := fun t => V₀ ![R n, t] - V₀ ![-R n, t]) fun t ht => by
        rw [uIoc_of_le (by linarith : -R n ≤ R n)] at ht
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (hCbd t ⟨ht.1.le, ht.2⟩).1
      rw [Real.norm_eq_abs] at hle
      have hlen : |R n - -R n| = 2 * R n := by rw [abs_of_pos (by linarith)]; ring
      rwa [hlen] at hle
    have hI1' : |∫ t in (-R n)..(R n), (V₁ ![t, R n] - V₁ ![t, -R n])| ≤ 2 * C * (2 * R n) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R n) (b := R n)
        (C := 2 * C) (f := fun t => V₁ ![t, R n] - V₁ ![t, -R n]) fun t ht => by
        rw [uIoc_of_le (by linarith : -R n ≤ R n)] at ht
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (hCbd t ⟨ht.1.le, ht.2⟩).2
      rw [Real.norm_eq_abs] at hle
      have hlen : |R n - -R n| = 2 * R n := by rw [abs_of_pos (by linarith)]; ring
      rwa [hlen] at hle
    have hfin : 2 * C * (2 * R n) + 2 * C * (2 * R n) < ε := by
      have : 8 * C * R n < 8 * ((ε / 8) / R n) * R n := by nlinarith
      have hsim : 8 * ((ε / 8) / R n) * R n = ε := by field_simp
      linarith
    exact (abs_add_le _ _).trans_lt (by linarith)
  exact tendsto_nhds_unique hlim_int hlim_zero

theorem integral_linRicci_null_eq_neg_areaSecondDeriv
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec))
    (hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s y)| +
        |transverseDivField h 3 (edgePoint x₀ s y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  let V₀ : (Fin 2 → ℝ) → ℝ := fun y => transverseDivField h 2 (edgePoint x₀ s y)
  let V₁ : (Fin 2 → ℝ) → ℝ := fun y => transverseDivField h 3 (edgePoint x₀ s y)
  have hV₀ : ContDiff ℝ 1 V₀ :=
    ((smooth_transverseDivField hh 2).comp (contDiff_edgePoint_y x₀ s)).of_le (by simp)
  have hV₁ : ContDiff ℝ 1 V₁ :=
    ((smooth_transverseDivField hh 3).comp (contDiff_edgePoint_y x₀ s)).of_le (by simp)
  have hdiv_eq : ∀ y : Fin 2 → ℝ, pd 0 V₀ y + pd 1 V₁ y =
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec +
        (1 / 2) * nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y) := by
    intro y
    have h0 := pd_comp_edgePoint (x₀ := x₀) (s := s) (y := y)
      ((smooth_transverseDivField hh 2).differentiable (by simp) _) 0
    have h1 := pd_comp_edgePoint (x₀ := x₀) (s := s) (y := y)
      ((smooth_transverseDivField hh 3).differentiable (by simp) _) 1
    have hpt := linRicci_null_eq_transverse_div_sub_area hh hsymm (edgePoint x₀ s y)
    change pd 0 V₀ y + pd 1 V₁ y = _
    rw [h0, h1]
    change pd 2 (transverseDivField h 2) (edgePoint x₀ s y) +
      pd 3 (transverseDivField h 3) (edgePoint x₀ s y) = _
    linarith
  have hint_div : Integrable (fun y : Fin 2 → ℝ => pd 0 V₀ y + pd 1 V₁ y) :=
    (hintRicci.add (hintArea.const_mul (1 / 2))).congr (Eventually.of_forall fun y => (hdiv_eq y).symm)
  have hzero : ∫ y : Fin 2 → ℝ, (pd 0 V₀ y + pd 1 V₁ y) = 0 :=
    integral_plane_div_eq_zero_of_littleO hV₀ hV₁ hint_div hdecay
  have hsum : ∫ y : Fin 2 → ℝ,
      (quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec +
        (1 / 2) * nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)) = 0 := by
    rw [← hzero]
    exact integral_congr_ae (Eventually.of_forall fun y => (hdiv_eq y).symm)
  rw [integral_add hintRicci (hintArea.const_mul (1 / 2)), integral_const_mul] at hsum
  unfold areaSecondDeriv
  linarith

theorem integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec))
    (hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)))
    (hderiv : ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => h z a b) (edgePoint x₀ s y)| ≤ C / (1 + ‖y‖) ^ 2) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  obtain ⟨C, hC⟩ := hderiv
  have hV_bd : ∀ (i : Fin 4) (y : Fin 2 → ℝ),
      |transverseDivField h i (edgePoint x₀ s y)| ≤ 6 * C / (1 + ‖y‖) ^ 2 := by
    intro i y
    have d0 := hh.apply_differentiableAt isOpen_univ (mem_univ (edgePoint x₀ s y))
    have hq : (fun z => quad (h z) stdNullVec stdNullVec) =
        fun z => h z 0 0 + h z 0 1 + h z 1 0 + h z 1 1 := funext fun z => quad_stdNullVec (h z)
    unfold transverseDivField nullDeriv
    rw [hq, pd_add (d0 i 0) (d0 i 1) 0, pd_add (d0 i 0) (d0 i 1) 1,
      pd_add (((d0 0 0).fun_add (d0 0 1)).fun_add (d0 1 0)) (d0 1 1) i,
      pd_add ((d0 0 0).fun_add (d0 0 1)) (d0 1 0) i,
      pd_add (d0 0 0) (d0 0 1) i]
    have b1 := hC y i 0 0; have b2 := hC y i 1 0
    have b3 := hC y i 0 1; have b4 := hC y i 1 1
    have b5 := hC y 0 0 i; have b6 := hC y 0 1 i
    have b7 := hC y 1 0 i; have b8 := hC y 1 1 i
    have h6 : 4 * (C / (1 + ‖y‖) ^ 2) + 1 / 2 * (4 * (C / (1 + ‖y‖) ^ 2)) =
        6 * C / (1 + ‖y‖) ^ 2 := by ring
    calc _ ≤ |pd 0 (fun z => h z i 0) (edgePoint x₀ s y) + pd 0 (fun z => h z i 1) (edgePoint x₀ s y) +
            (pd 1 (fun z => h z i 0) (edgePoint x₀ s y) + pd 1 (fun z => h z i 1) (edgePoint x₀ s y))| +
          |1 / 2 * (pd i (fun z => h z 0 0) (edgePoint x₀ s y) + pd i (fun z => h z 0 1) (edgePoint x₀ s y) +
            pd i (fun z => h z 1 0) (edgePoint x₀ s y) + pd i (fun z => h z 1 1) (edgePoint x₀ s y))| := abs_sub _ _
      _ ≤ (|pd 0 (fun z => h z i 0) (edgePoint x₀ s y)| + |pd 0 (fun z => h z i 1) (edgePoint x₀ s y)| +
            (|pd 1 (fun z => h z i 0) (edgePoint x₀ s y)| + |pd 1 (fun z => h z i 1) (edgePoint x₀ s y)|)) +
          1 / 2 * (|pd i (fun z => h z 0 0) (edgePoint x₀ s y)| + |pd i (fun z => h z 0 1) (edgePoint x₀ s y)| +
            |pd i (fun z => h z 1 0) (edgePoint x₀ s y)| + |pd i (fun z => h z 1 1) (edgePoint x₀ s y)|) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          refine add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)))
            (mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
              (by norm_num))
      _ ≤ 6 * C / (1 + ‖y‖) ^ 2 := by linarith
  have hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s y)| +
        |transverseDivField h 3 (edgePoint x₀ s y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun y : Fin 2 → ℝ => (12 * C) * (‖y‖ * (1 / (1 + ‖y‖) ^ 2)))
        (cocompact (Fin 2 → ℝ)) (𝓝 0) := by
      simpa using tendsto_norm_mul_inv_one_add_sq.const_mul (12 * C)
    refine squeeze_zero (fun y => by positivity) (fun y => ?_) hlim
    have h12 : 6 * C / (1 + ‖y‖) ^ 2 + 6 * C / (1 + ‖y‖) ^ 2 = 12 * C / (1 + ‖y‖) ^ 2 := by ring
    have hsum : |transverseDivField h 2 (edgePoint x₀ s y)| +
        |transverseDivField h 3 (edgePoint x₀ s y)| ≤ 12 * C / (1 + ‖y‖) ^ 2 := by
      linarith [hV_bd 2 y, hV_bd 3 y]
    calc ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s y)| +
            |transverseDivField h 3 (edgePoint x₀ s y)|)
        ≤ ‖y‖ * (12 * C / (1 + ‖y‖) ^ 2) := mul_le_mul_of_nonneg_left hsum (norm_nonneg y)
      _ = (12 * C) * (‖y‖ * (1 / (1 + ‖y‖) ^ 2)) := by ring
  exact integral_linRicci_null_eq_neg_areaSecondDeriv hh hsymm x₀ s hintRicci hintArea hdecay

theorem integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hderiv1 : ∃ C₁ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => h z a b) (edgePoint x₀ s y)| ≤ C₁ / (1 + ‖y‖) ^ 2)
    (hderiv2 : ∃ C₂ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h z a b)) (edgePoint x₀ s y)| ≤ C₂ / (1 + ‖y‖) ^ 3) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)) ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  obtain ⟨C₂, hC₂⟩ := hderiv2
  have hcont_pd2 : ∀ a b c d : Fin 4, Continuous (fun y : Fin 2 → ℝ =>
      pd c (pd d (fun z => h z a b)) (edgePoint x₀ s y)) := fun a b c d =>
    (contDiffOn_univ.1 (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hh a b) d) c)).continuous.comp
      (contDiff_edgePoint_y x₀ s).continuous
  have hric_bd : ∀ (b d : Fin 4) (y : Fin 2 → ℝ),
      |linRicci h b d (edgePoint x₀ s y)| ≤ 8 * C₂ / (1 + ‖y‖) ^ 3 := fun b d y => by
    unfold linRicci
    have hterm : ∀ a : Fin 4, |linRiemann h a b a d (edgePoint x₀ s y)| ≤ 2 * C₂ / (1 + ‖y‖) ^ 3 := by
      intro a
      rw [linRiemann_formula isOpen_univ hh (mem_univ _) a b a d, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hη : |minkowskiMat (d := 4) a a| = 1 := by
        fin_cases a <;> simp [minkowskiMat, minkowskiDiag]
      rw [hη, mul_one]
      have b1 := hC₂ y d a a b
      have b2 := hC₂ y d b a a
      have b3 := hC₂ y a a d b
      have b4 := hC₂ y a b d a
      have hmul4 : 4 * (C₂ / (1 + ‖y‖) ^ 3) = 4 * C₂ / (1 + ‖y‖) ^ 3 := by ring
      have hmul2 : 1 / 2 * (4 * C₂ / (1 + ‖y‖) ^ 3) = 2 * C₂ / (1 + ‖y‖) ^ 3 := by ring
      have h4 : |pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y) -
          pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y) -
          pd d (pd b (fun z => h z a a)) (edgePoint x₀ s y) +
          pd d (pd a (fun z => h z a b)) (edgePoint x₀ s y)| ≤ 4 * C₂ / (1 + ‖y‖) ^ 3 := by
        have h12 := abs_sub (pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y))
          (pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y))
        have h123 := abs_sub (pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y) -
          pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y))
          (pd d (pd b (fun z => h z a a)) (edgePoint x₀ s y))
        have h1234 := abs_add_le (pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y) -
          pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y) -
          pd d (pd b (fun z => h z a a)) (edgePoint x₀ s y))
          (pd d (pd a (fun z => h z a b)) (edgePoint x₀ s y))
        linarith
      linarith
    calc |∑ a : Fin 4, linRiemann h a b a d (edgePoint x₀ s y)|
        ≤ ∑ a : Fin 4, |linRiemann h a b a d (edgePoint x₀ s y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 4, (2 * C₂ / (1 + ‖y‖) ^ 3) := Finset.sum_le_sum fun a _ => hterm a
      _ = 8 * C₂ / (1 + ‖y‖) ^ 3 := by simp; ring
  have hcont_ric : ∀ b d : Fin 4, Continuous (fun y : Fin 2 → ℝ =>
      linRicci h b d (edgePoint x₀ s y)) := fun b d => by
    have heq : (fun y : Fin 2 → ℝ => linRicci h b d (edgePoint x₀ s y)) =
        fun y => ∑ a : Fin 4, 1 / 2 * minkowskiMat a a *
          (pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y) -
            pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y) -
            pd d (pd b (fun z => h z a a)) (edgePoint x₀ s y) +
            pd d (pd a (fun z => h z a b)) (edgePoint x₀ s y)) :=
      funext fun y => Finset.sum_congr rfl fun a _ => linRiemann_formula isOpen_univ hh (mem_univ _) a b a d
    rw [heq]
    have ht : ∀ a : Fin 4, Continuous (fun y : Fin 2 → ℝ => 1 / 2 * minkowskiMat a a *
        (pd a (pd b (fun z => h z d a)) (edgePoint x₀ s y) -
          pd a (pd a (fun z => h z d b)) (edgePoint x₀ s y) -
          pd d (pd b (fun z => h z a a)) (edgePoint x₀ s y) +
          pd d (pd a (fun z => h z a b)) (edgePoint x₀ s y))) := fun a =>
      continuous_const.mul ((((hcont_pd2 d a a b).sub (hcont_pd2 d b a a)).sub
        (hcont_pd2 a a d b)).add (hcont_pd2 a b d a))
    simp only [Fin.sum_univ_four]
    exact (((ht 0).add (ht 1)).add (ht 2)).add (ht 3)
  have hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec) := by
    refine (integrable_inv_one_add_norm_cube.const_mul (32 * C₂)).mono' ?_
      (Eventually.of_forall fun y => ?_)
    · have heq : (fun y : Fin 2 → ℝ => quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec) =
          fun y => linRicci h 0 0 (edgePoint x₀ s y) + linRicci h 0 1 (edgePoint x₀ s y) +
            linRicci h 1 0 (edgePoint x₀ s y) + linRicci h 1 1 (edgePoint x₀ s y) :=
        funext fun y => by rw [quad_stdNullVec]; rfl
      rw [heq]
      exact ((((hcont_ric 0 0).add (hcont_ric 0 1)).add (hcont_ric 1 0)).add
        (hcont_ric 1 1)).aestronglyMeasurable
    · rw [quad_stdNullVec, Real.norm_eq_abs]
      simp only [linRicciMatrix, Matrix.of_apply]
      have h1 := abs_add_le
        (linRicci h 0 0 (edgePoint x₀ s y) + linRicci h 0 1 (edgePoint x₀ s y) +
          linRicci h 1 0 (edgePoint x₀ s y)) (linRicci h 1 1 (edgePoint x₀ s y))
      have h2 := abs_add_le
        (linRicci h 0 0 (edgePoint x₀ s y) + linRicci h 0 1 (edgePoint x₀ s y))
        (linRicci h 1 0 (edgePoint x₀ s y))
      have h3 := abs_add_le (linRicci h 0 0 (edgePoint x₀ s y)) (linRicci h 0 1 (edgePoint x₀ s y))
      have b00 := hric_bd 0 0 y; have b01 := hric_bd 0 1 y
      have b10 := hric_bd 1 0 y; have b11 := hric_bd 1 1 y
      have heq : 32 * C₂ * (1 / (1 + ‖y‖) ^ 3) =
          8 * C₂ / (1 + ‖y‖) ^ 3 + 8 * C₂ / (1 + ‖y‖) ^ 3 +
          8 * C₂ / (1 + ‖y‖) ^ 3 + 8 * C₂ / (1 + ‖y‖) ^ 3 := by ring
      rw [heq]
      linarith
  have hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)) := by
    have hcontA : Continuous (fun y : Fin 2 → ℝ =>
        nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)) :=
      (smooth_nullDeriv (smooth_nullDeriv
        ((contDiff_of_smooth_univ hh 2 2).add (contDiff_of_smooth_univ hh 3 3)))).continuous.comp
        (contDiff_edgePoint_y x₀ s).continuous
    refine (integrable_inv_one_add_norm_cube.const_mul (8 * C₂)).mono' hcontA.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h1 : nullDeriv (fun z => h z 2 2 + h z 3 3) = fun z =>
        pd 0 (fun w => h w 2 2) z + pd 0 (fun w => h w 3 3) z +
        (pd 1 (fun w => h w 2 2) z + pd 1 (fun w => h w 3 3) z) := by
      ext z; unfold nullDeriv
      have d0 := hh.apply_differentiableAt isOpen_univ (mem_univ z)
      rw [pd_add (d0 2 2) (d0 3 3) 0, pd_add (d0 2 2) (d0 3 3) 1]
    have d2 : ∀ a u v : Fin 4, DifferentiableAt ℝ (pd a (fun z => h z u v)) (edgePoint x₀ s y) :=
      fun a u v => differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh u v) a) (mem_univ _)
    rw [Real.norm_eq_abs]
    change |pd 0 (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y) +
      pd 1 (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)| ≤ _
    rw [h1,
      pd_add ((d2 0 2 2).fun_add (d2 0 3 3)) ((d2 1 2 2).fun_add (d2 1 3 3)) 0,
      pd_add (d2 0 2 2) (d2 0 3 3) 0, pd_add (d2 1 2 2) (d2 1 3 3) 0,
      pd_add ((d2 0 2 2).fun_add (d2 0 3 3)) ((d2 1 2 2).fun_add (d2 1 3 3)) 1,
      pd_add (d2 0 2 2) (d2 0 3 3) 1, pd_add (d2 1 2 2) (d2 1 3 3) 1]
    refine ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)))
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))))).trans ?_
    have heq : 8 * C₂ * (1 / (1 + ‖y‖) ^ 3) = 8 * (C₂ / (1 + ‖y‖) ^ 3) := by ring
    rw [heq]
    linarith [hC₂ y 2 2 0 0, hC₂ y 3 3 0 0, hC₂ y 2 2 0 1, hC₂ y 3 3 0 1,
      hC₂ y 2 2 1 0, hC₂ y 3 3 1 0, hC₂ y 2 2 1 1, hC₂ y 3 3 1 1]
  exact ⟨hintRicci, hintArea,
    integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay hh hsymm x₀ s
      hintRicci hintArea hderiv1⟩

theorem linRicciMatrix_pullbackPerturbation
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h)
    (g : PoincareCover) (x : Fin 4 → ℝ) :
    let Λ := (sl2c_to_lorentz g.2).val
    linRicciMatrix (pullbackPerturbation g h) x =
      Λᵀ * linRicciMatrix h (Λ *ᵥ x + g.1) * Λ := by
  intro Λ
  let L := sl2c_to_lorentz g.2
  have hh' : Smooth Set.univ (pullbackPerturbation g h) := smooth_pullbackPerturbation g hh
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => Λ *ᵥ z + g.1) :=
    (Matrix.mulVecLin Λ).toContinuousLinearMap.contDiff.add contDiff_const
  have hpd2 : ∀ (p q u v : Fin 4),
      pd p (pd q (fun z => pullbackPerturbation g h z u v)) x =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          Λ μ u * Λ ν v * Λ α q * Λ β p * pd β (pd α (fun z => h z μ ν)) (Λ *ᵥ x + g.1) := by
    intro p q u v
    have heq : (fun z => pullbackPerturbation g h z u v) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ u * Λ ν v * h (Λ *ᵥ z + g.1) μ ν := by
      ext z
      simp only [pullbackPerturbation, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Λ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have hcomp_s : ∀ μ ν : Fin 4, ContDiff ℝ ∞ (fun z => h (Λ *ᵥ z + g.1) μ ν) := fun μ ν =>
      (contDiff_of_smooth_univ hh μ ν).comp haff
    have h1 : pd q (fun z => pullbackPerturbation g h z u v) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          Λ μ u * Λ ν v * pd q (fun w => h (Λ *ᵥ w + g.1) μ ν) z := by
      ext z
      rw [heq, pd_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hcomp_s μ ν).differentiable (by simp) z).const_mul _)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_sum Finset.univ (fun ν _ => ((hcomp_s μ ν).differentiable (by simp) z).const_mul _)]
      exact Finset.sum_congr rfl fun ν _ =>
        pd_const_mul _ ((hcomp_s μ ν).differentiable (by simp) z) q
    rw [h1, pd_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn q) (mem_univ x)).const_mul _)]
    have hstep : ∑ μ : Fin 4, pd p (fun z => ∑ ν : Fin 4,
        Λ μ u * Λ ν v * pd q (fun w => h (Λ *ᵥ w + g.1) μ ν) z) x =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          Λ μ u * Λ ν v * Λ α q * Λ β p * pd β (pd α (fun z => h z μ ν)) (Λ *ᵥ x + g.1) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_sum Finset.univ (fun ν _ => (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn q) (mem_univ x)).const_mul _)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn q) (mem_univ x)) p,
        pd_pd_comp_affine Λ g.1 (contDiff_of_smooth_univ hh μ ν) p q x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [hstep, sum4_reindex]
  have hcontract : ∀ (F : Fin 4 → Fin 4 → ℝ),
      ∑ a : Fin 4, minkowskiMat a a * ∑ α : Fin 4, ∑ β : Fin 4, Λ α a * Λ β a * F α β =
        ∑ α : Fin 4, minkowskiMat α α * F α α := fun F => by
    calc ∑ a : Fin 4, minkowskiMat a a * ∑ α : Fin 4, ∑ β : Fin 4, Λ α a * Λ β a * F α β
        = ∑ α : Fin 4, ∑ β : Fin 4, (∑ a : Fin 4, minkowskiMat a a * Λ α a * Λ β a) * F α β := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ α : Fin 4, ∑ β : Fin 4, minkowskiMat α β * F α β := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [lorentz_inv_metric_sum L α β]
      _ = ∑ α : Fin 4, minkowskiMat α α * F α α := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single α]
          · intro β _ hβα; rw [minkowskiMat_offdiag (Ne.symm hβα), zero_mul]
          · simp
  ext b d
  simp only [linRicciMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : linRicci (pullbackPerturbation g h) b d x =
      1 / 2 * ∑ a : Fin 4, minkowskiMat a a *
        (pd a (pd b (fun z => pullbackPerturbation g h z d a)) x -
          pd a (pd a (fun z => pullbackPerturbation g h z d b)) x -
          pd d (pd b (fun z => pullbackPerturbation g h z a a)) x +
          pd d (pd a (fun z => pullbackPerturbation g h z a b)) x) := by
    unfold linRicci; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [linRiemann_formula isOpen_univ hh' (mem_univ x) a b a d]; ring
  have hR : ∑ k : Fin 4, (∑ i : Fin 4, Λ i b * linRicci h i k (Λ *ᵥ x + g.1)) * Λ k d =
      1 / 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d *
        ∑ α : Fin 4, minkowskiMat α α *
          (pd α (pd μ (fun z => h z ν α)) (Λ *ᵥ x + g.1) -
            pd α (pd α (fun z => h z ν μ)) (Λ *ᵥ x + g.1) -
            pd ν (pd μ (fun z => h z α α)) (Λ *ᵥ x + g.1) +
            pd ν (pd α (fun z => h z α μ)) (Λ *ᵥ x + g.1)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    unfold linRicci
    simp_rw [linRiemann_formula isOpen_univ hh (mem_univ (Λ *ᵥ x + g.1)), Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [hL, hR]
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 : ∑ a : Fin 4, minkowskiMat a a * pd a (pd b (fun z => pullbackPerturbation g h z d a)) x =
      ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d *
        ∑ α : Fin 4, minkowskiMat α α * pd α (pd μ (fun z => h z ν α)) (Λ *ᵥ x + g.1) := by
    have hrew : ∀ a : Fin 4, pd a (pd b (fun z => pullbackPerturbation g h z d a)) x =
        ∑ β : Fin 4, ∑ σ : Fin 4, Λ β a * Λ σ a *
          (∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d * pd β (pd μ (fun z => h z ν σ)) (Λ *ᵥ x + g.1)) := by
      intro a
      rw [hpd2 a b d a]
      calc ∑ μ, ∑ β, ∑ ν, ∑ σ, Λ ν d * Λ σ a * Λ μ b * Λ β a *
              pd β (pd μ (fun z => h z ν σ)) (Λ *ᵥ x + g.1)
          = ∑ β, ∑ μ, ∑ ν, ∑ σ, Λ ν d * Λ σ a * Λ μ b * Λ β a *
              pd β (pd μ (fun z => h z ν σ)) (Λ *ᵥ x + g.1) := Finset.sum_comm
        _ = ∑ β, ∑ μ, ∑ σ, ∑ ν, Λ ν d * Λ σ a * Λ μ b * Λ β a *
              pd β (pd μ (fun z => h z ν σ)) (Λ *ᵥ x + g.1) :=
            Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        _ = ∑ β, ∑ σ, ∑ μ, ∑ ν, Λ ν d * Λ σ a * Λ μ b * Λ β a *
              pd β (pd μ (fun z => h z ν σ)) (Λ *ᵥ x + g.1) :=
            Finset.sum_congr rfl fun β _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hrew]
    rw [hcontract]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
  have hT2 : ∑ a : Fin 4, minkowskiMat a a * pd a (pd a (fun z => pullbackPerturbation g h z d b)) x =
      ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d *
        ∑ α : Fin 4, minkowskiMat α α * pd α (pd α (fun z => h z ν μ)) (Λ *ᵥ x + g.1) := by
    have hrew : ∀ a : Fin 4, pd a (pd a (fun z => pullbackPerturbation g h z d b)) x =
        ∑ α : Fin 4, ∑ β : Fin 4, Λ α a * Λ β a *
          (∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d * pd β (pd α (fun z => h z ν μ)) (Λ *ᵥ x + g.1)) := by
      intro a
      rw [hpd2 a a d b]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hrew]
    rw [hcontract]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
  have hT3 : ∑ a : Fin 4, minkowskiMat a a * pd d (pd b (fun z => pullbackPerturbation g h z a a)) x =
      ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d *
        ∑ α : Fin 4, minkowskiMat α α * pd ν (pd μ (fun z => h z α α)) (Λ *ᵥ x + g.1) := by
    have hrew : ∀ a : Fin 4, pd d (pd b (fun z => pullbackPerturbation g h z a a)) x =
        ∑ ρ : Fin 4, ∑ σ : Fin 4, Λ ρ a * Λ σ a *
          (∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d * pd ν (pd μ (fun z => h z ρ σ)) (Λ *ᵥ x + g.1)) := by
      intro a
      rw [hpd2 d b a a, sum4_reindex]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hrew]
    rw [hcontract]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
  have hT4 : ∑ a : Fin 4, minkowskiMat a a * pd d (pd a (fun z => pullbackPerturbation g h z a b)) x =
      ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d *
        ∑ α : Fin 4, minkowskiMat α α * pd ν (pd α (fun z => h z α μ)) (Λ *ᵥ x + g.1) := by
    have hrew : ∀ a : Fin 4, pd d (pd a (fun z => pullbackPerturbation g h z a b)) x =
        ∑ α : Fin 4, ∑ ρ : Fin 4, Λ α a * Λ ρ a *
          (∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ b * Λ ν d * pd ν (pd α (fun z => h z ρ μ)) (Λ *ᵥ x + g.1)) := by
      intro a
      rw [hpd2 d a a b]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc ∑ ν, ∑ ρ, ∑ μ, Λ ρ a * Λ μ b * Λ α a * Λ ν d *
              pd ν (pd α (fun z => h z ρ μ)) (Λ *ᵥ x + g.1)
          = ∑ ρ, ∑ ν, ∑ μ, Λ ρ a * Λ μ b * Λ α a * Λ ν d *
              pd ν (pd α (fun z => h z ρ μ)) (Λ *ᵥ x + g.1) := Finset.sum_comm
        _ = ∑ ρ, ∑ μ, ∑ ν, Λ ρ a * Λ μ b * Λ α a * Λ ν d *
              pd ν (pd α (fun z => h z ρ μ)) (Λ *ᵥ x + g.1) :=
            Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hrew]
    rw [hcontract]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ => by ring
  rw [hT1, hT2, hT3, hT4]

theorem areaAccel_eq_areaSecondDeriv_pullback
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (g : PoincareCover) (s : ℝ) :
    areaAccel h g s = areaSecondDeriv (pullbackPerturbation g h) 0 s := by
  have hh' : Smooth Set.univ (pullbackPerturbation g h) := smooth_pullbackPerturbation g hh
  let F : (Fin 4 → ℝ) → ℝ := fun z =>
    pullbackPerturbation g h z 2 2 + pullbackPerturbation g h z 3 3
  have hFs : ContDiff ℝ ∞ F :=
    (contDiff_of_smooth_univ hh' 2 2).add (contDiff_of_smooth_univ hh' 3 3)
  have hF1 : ContDiff ℝ ∞ (nullDeriv F) := smooth_nullDeriv hFs
  unfold areaAccel areaSecondDeriv
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hstep1 : deriv (fun τ => F (stdEdgeParam τ y)) =
      fun τ => nullDeriv F (edgePoint 0 τ y) := by
    ext τ
    have heq : (fun t => F (stdEdgeParam t y)) = fun t => F (edgePoint 0 t y) :=
      funext fun t => by rw [edgePoint_zero]
    rw [heq]
    exact (hasDerivAt_comp_edgePoint (hFs.differentiable (by simp) _)).deriv
  change deriv (deriv (fun τ => F (stdEdgeParam τ y))) s = nullDeriv (nullDeriv F) (edgePoint 0 s y)
  rw [hstep1]
  exact (hasDerivAt_comp_edgePoint (hF1.differentiable (by simp) _)).deriv

theorem integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (g : PoincareCover) (s : ℝ)
    (hdecay : ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
    -areaAccel h g s := by
  let Λ := (sl2c_to_lorentz g.2).val
  let h' := pullbackPerturbation g h
  have hh' : Smooth Set.univ h' := smooth_pullbackPerturbation g hh
  have hsymm' : ∀ x, (h' x)ᵀ = h' x := symm_pullbackPerturbation g hsymm
  obtain ⟨C, hC⟩ := hdecay
  let M : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |Λ i j|
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΛ_le : ∀ i j : Fin 4, |Λ i j| ≤ M := fun i j =>
    (Finset.single_le_sum (fun b _ => abs_nonneg (Λ i b)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (Λ a b))
        (Finset.mem_univ i))
  have haff : ContDiff ℝ ∞ (fun z : Fin 4 → ℝ => Λ *ᵥ z + g.1) :=
    (Matrix.mulVecLin Λ).toContinuousLinearMap.contDiff.add contDiff_const
  have hderiv1 : ∃ C₁ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => h' z a b) (edgePoint 0 s y)| ≤ C₁ / (1 + ‖y‖) ^ 2 := by
    refine ⟨64 * M ^ 3 * C, fun y a b c => ?_⟩
    have heq : (fun z => h' z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν := by
      ext z
      simp only [h', pullbackPerturbation, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Λ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have hcomp_s : ∀ μ ν : Fin 4, ContDiff ℝ ∞ (fun z => h (Λ *ᵥ z + g.1) μ ν) := fun μ ν =>
      (contDiff_of_smooth_univ hh μ ν).comp haff
    rw [heq, pd_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      ((hcomp_s μ ν).differentiable (by simp) _).const_mul _)]
    have hpt : Λ *ᵥ edgePoint 0 s y + g.1 = poincareEdgeParam g s y := by
      rw [edgePoint_zero]; rfl
    have hbd_μ : ∀ μ : Fin 4,
        |pd c (fun z => ∑ ν : Fin 4, Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν) (edgePoint 0 s y)| ≤
          16 * M ^ 3 * C / (1 + ‖y‖) ^ 2 := fun μ => by
      rw [pd_sum Finset.univ (fun ν _ => ((hcomp_s μ ν).differentiable (by simp) _).const_mul _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbd_ν : ∀ ν : Fin 4,
          |pd c (fun z => Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν) (edgePoint 0 s y)| ≤
            4 * M ^ 3 * C / (1 + ‖y‖) ^ 2 := fun ν => by
        rw [pd_const_mul _ ((hcomp_s μ ν).differentiable (by simp) _) c,
          pd_comp_affine Λ g.1 ((contDiff_of_smooth_univ hh μ ν).differentiable (by simp) _) c,
          hpt, abs_mul, abs_mul]
        have hsum : |∑ α : Fin 4, Λ α c * pd α (fun z => h z μ ν) (poincareEdgeParam g s y)| ≤
            4 * M * C / (1 + ‖y‖) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ α : Fin 4, |Λ α c * pd α (fun z => h z μ ν) (poincareEdgeParam g s y)|
              ≤ ∑ _α : Fin 4, (M * (C / (1 + ‖y‖) ^ 2)) :=
                Finset.sum_le_sum fun α _ => by
                  rw [abs_mul]
                  exact mul_le_mul (hΛ_le α c) (hC y μ ν α 0).1 (abs_nonneg _) hMnn
            _ = 4 * M * C / (1 + ‖y‖) ^ 2 := by simp; ring
        calc |Λ μ a| * |Λ ν b| * |∑ α : Fin 4, Λ α c * pd α (fun z => h z μ ν) (poincareEdgeParam g s y)|
            ≤ (M * M) * (4 * M * C / (1 + ‖y‖) ^ 2) :=
              mul_le_mul (mul_le_mul (hΛ_le μ a) (hΛ_le ν b) (abs_nonneg _) hMnn) hsum
                (abs_nonneg _) (by positivity)
          _ = 4 * M ^ 3 * C / (1 + ‖y‖) ^ 2 := by ring
      calc ∑ ν : Fin 4, |pd c (fun z => Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν) (edgePoint 0 s y)|
          ≤ ∑ _ν : Fin 4, (4 * M ^ 3 * C / (1 + ‖y‖) ^ 2) := Finset.sum_le_sum fun ν _ => hbd_ν ν
        _ = 16 * M ^ 3 * C / (1 + ‖y‖) ^ 2 := by simp; ring
    calc _ ≤ ∑ μ : Fin 4, |pd c (fun z => ∑ ν : Fin 4,
            Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν) (edgePoint 0 s y)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _μ : Fin 4, (16 * M ^ 3 * C / (1 + ‖y‖) ^ 2) := Finset.sum_le_sum fun μ _ => hbd_μ μ
      _ = 64 * M ^ 3 * C / (1 + ‖y‖) ^ 2 := by simp; ring
  have hderiv2 : ∃ C₂ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h' z a b)) (edgePoint 0 s y)| ≤ C₂ / (1 + ‖y‖) ^ 3 := by
    refine ⟨256 * M ^ 4 * C, fun y a b c d => ?_⟩
    have heq : (fun z => h' z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4, Λ μ a * Λ ν b * h (Λ *ᵥ z + g.1) μ ν := by
      ext z
      simp only [h', pullbackPerturbation, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Λ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have hcomp_s : ∀ μ ν : Fin 4, ContDiff ℝ ∞ (fun z => h (Λ *ᵥ z + g.1) μ ν) := fun μ ν =>
      (contDiff_of_smooth_univ hh μ ν).comp haff
    have h1 : pd d (fun z => h' z a b) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          Λ μ a * Λ ν b * pd d (fun w => h (Λ *ᵥ w + g.1) μ ν) z := by
      ext z
      rw [heq, pd_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hcomp_s μ ν).differentiable (by simp) z).const_mul _)]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pd_sum Finset.univ (fun ν _ => ((hcomp_s μ ν).differentiable (by simp) z).const_mul _)]
      exact Finset.sum_congr rfl fun ν _ =>
        pd_const_mul _ ((hcomp_s μ ν).differentiable (by simp) z) d
    have hpt : Λ *ᵥ edgePoint 0 s y + g.1 = poincareEdgeParam g s y := by
      rw [edgePoint_zero]; rfl
    rw [h1, pd_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
      (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn d) (mem_univ _)).const_mul _)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hbd_μ : ∀ μ : Fin 4,
        |pd c (fun z => ∑ ν : Fin 4,
          Λ μ a * Λ ν b * pd d (fun w => h (Λ *ᵥ w + g.1) μ ν) z) (edgePoint 0 s y)| ≤
          64 * M ^ 4 * C / (1 + ‖y‖) ^ 3 := fun μ => by
      rw [pd_sum Finset.univ (fun ν _ => (differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn d) (mem_univ _)).const_mul _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbd_ν : ∀ ν : Fin 4,
          |pd c (fun z => Λ μ a * Λ ν b * pd d (fun w => h (Λ *ᵥ w + g.1) μ ν) z) (edgePoint 0 s y)| ≤
            16 * M ^ 4 * C / (1 + ‖y‖) ^ 3 := fun ν => by
        rw [pd_const_mul _ (differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hcomp_s μ ν).contDiffOn d) (mem_univ _)) c,
          pd_pd_comp_affine Λ g.1 (contDiff_of_smooth_univ hh μ ν) c d (edgePoint 0 s y),
          hpt, abs_mul, abs_mul]
        have hsum : |∑ α : Fin 4, ∑ β : Fin 4,
            Λ α d * Λ β c * pd β (pd α (fun z => h z μ ν)) (poincareEdgeParam g s y)| ≤
            16 * M ^ 2 * C / (1 + ‖y‖) ^ 3 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ α : Fin 4, |∑ β : Fin 4,
                Λ α d * Λ β c * pd β (pd α (fun z => h z μ ν)) (poincareEdgeParam g s y)|
              ≤ ∑ _α : Fin 4, (4 * M ^ 2 * C / (1 + ‖y‖) ^ 3) :=
                Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans <| by
                  calc ∑ β : Fin 4, |Λ α d * Λ β c *
                        pd β (pd α (fun z => h z μ ν)) (poincareEdgeParam g s y)|
                      ≤ ∑ _β : Fin 4, (M * M * (C / (1 + ‖y‖) ^ 3)) :=
                        Finset.sum_le_sum fun β _ => by
                          rw [abs_mul, abs_mul]
                          exact mul_le_mul (mul_le_mul (hΛ_le α d) (hΛ_le β c) (abs_nonneg _) hMnn)
                            (hC y μ ν β α).2 (abs_nonneg _) (by positivity)
                    _ = 4 * M ^ 2 * C / (1 + ‖y‖) ^ 3 := by simp; ring
            _ = 16 * M ^ 2 * C / (1 + ‖y‖) ^ 3 := by simp; ring
        calc |Λ μ a| * |Λ ν b| * _ ≤ (M * M) * (16 * M ^ 2 * C / (1 + ‖y‖) ^ 3) :=
              mul_le_mul (mul_le_mul (hΛ_le μ a) (hΛ_le ν b) (abs_nonneg _) hMnn) hsum
                (abs_nonneg _) (by positivity)
          _ = 16 * M ^ 4 * C / (1 + ‖y‖) ^ 3 := by ring
      calc ∑ ν : Fin 4, _ ≤ ∑ _ν : Fin 4, (16 * M ^ 4 * C / (1 + ‖y‖) ^ 3) :=
            Finset.sum_le_sum fun ν _ => hbd_ν ν
        _ = 64 * M ^ 4 * C / (1 + ‖y‖) ^ 3 := by simp; ring
    calc ∑ μ : Fin 4, _ ≤ ∑ _μ : Fin 4, (64 * M ^ 4 * C / (1 + ‖y‖) ^ 3) :=
          Finset.sum_le_sum fun μ _ => hbd_μ μ
      _ = 256 * M ^ 4 * C / (1 + ‖y‖) ^ 3 := by simp; ring
  have hmain := (integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay hh' hsymm' 0 s
    hderiv1 hderiv2).2.2
  rw [areaAccel_eq_areaSecondDeriv_pullback hh g s, ← hmain]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [h']
  have hcov : linRicciMatrix (pullbackPerturbation g h) (edgePoint 0 s y) =
      Λᵀ * linRicciMatrix h (Λ *ᵥ edgePoint 0 s y + g.1) * Λ :=
    linRicciMatrix_pullbackPerturbation hh g (edgePoint 0 s y)
  have hpt : Λ *ᵥ edgePoint 0 s y + g.1 = poincareEdgeParam g s y := by
    rw [edgePoint_zero]; rfl
  rw [hcov, quad_congr Λ, hpt]
  rfl

theorem integral_linRicci_poincare_eq_neg_areaAccel
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (g : PoincareCover) (s : ℝ) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
    -areaAccel h g s :=
  integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay
    hh.smooth hh.symm g s (hh.plane_deriv_decay g s)

end LinearizedRicciAreaIdentity

section ConvergentAreaDifferentiation

theorem hasDerivAt_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ}
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y) :
    ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      HasDerivAt (firstOrderArea h x₀) (areaFirstDeriv h x₀ s) s := by
  intro s hs
  let F : (Fin 4 → ℝ) → ℝ := fun z => h z 2 2 + h z 3 3
  have hFs : ContDiff ℝ ∞ F :=
    (contDiff_of_smooth_univ hh 2 2).add (contDiff_of_smooth_univ hh 3 3)
  have hF1s : ContDiff ℝ ∞ (nullDeriv F) := smooth_nullDeriv hFs
  have hint_s : Integrable (fun y : Fin 2 → ℝ => F (edgePoint x₀ s y)) volume := by
    have hcont_s : Continuous (fun y : Fin 2 → ℝ => F (edgePoint x₀ s y)) :=
      hFs.continuous.comp (contDiff_edgePoint_y x₀ s).continuous
    refine (hint0.norm.add (hB₁.const_mul |s - s₀|)).mono' hcont_s.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hmvt : ‖F (edgePoint x₀ s y) - F (edgePoint x₀ s₀ y)‖ ≤ B₁ y * ‖s - s₀‖ :=
      (convex_Ioo (s₀ - δ) (s₀ + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ => F (edgePoint x₀ τ y))
        (f' := fun τ => nullDeriv F (edgePoint x₀ τ y))
        (fun τ _ => (hasDerivAt_comp_edgePoint (hFs.differentiable (by simp) _)).hasDerivWithinAt)
        (fun τ hτ => by simpa [Real.norm_eq_abs] using hdom1 τ hτ y)
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩ hs
    simp only [Real.norm_eq_abs] at hmvt
    have htri : |F (edgePoint x₀ s y)| ≤ |F (edgePoint x₀ s₀ y)| + |F (edgePoint x₀ s y) - F (edgePoint x₀ s₀ y)| := by
      simpa using abs_add_le (F (edgePoint x₀ s₀ y)) (F (edgePoint x₀ s y) - F (edgePoint x₀ s₀ y))
    change |F (edgePoint x₀ s y)| ≤ |F (edgePoint x₀ s₀ y)| + |s - s₀| * B₁ y
    nlinarith
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Ioo (s₀ - δ) (s₀ + δ))
    (F := fun τ y => F (edgePoint x₀ τ y))
    (F' := fun τ y => nullDeriv F (edgePoint x₀ τ y))
    (bound := B₁)
    (isOpen_Ioo.mem_nhds hs)
    (Eventually.of_forall fun τ => (hFs.continuous.comp (contDiff_edgePoint_y x₀ τ).continuous).aestronglyMeasurable)
    hint_s
    (hF1s.continuous.comp (contDiff_edgePoint_y x₀ s).continuous).aestronglyMeasurable
    (Eventually.of_forall fun y τ hτ => by simpa [Real.norm_eq_abs] using hdom1 τ hτ y)
    hB₁
    (Eventually.of_forall fun y τ _ => hasDerivAt_comp_edgePoint (hFs.differentiable (by simp) _))
  exact hmain.2.const_mul (1 / 2)

theorem hasDerivAt_second_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ} (hδ : 0 < δ)
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ B₂ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y)
    (hdom2 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)| ≤ B₂ y) :
    HasDerivAt (deriv (firstOrderArea h x₀)) (areaSecondDeriv h x₀ s₀) s₀ ∧
      deriv (deriv (firstOrderArea h x₀)) s₀ = areaSecondDeriv h x₀ s₀ := by
  let F : (Fin 4 → ℝ) → ℝ := fun z => h z 2 2 + h z 3 3
  have hFs : ContDiff ℝ ∞ F :=
    (contDiff_of_smooth_univ hh 2 2).add (contDiff_of_smooth_univ hh 3 3)
  have hF1s : ContDiff ℝ ∞ (nullDeriv F) := smooth_nullDeriv hFs
  have hF2s : ContDiff ℝ ∞ (nullDeriv (nullDeriv F)) := smooth_nullDeriv hF1s
  have hs₀_mem : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hfirst := hasDerivAt_firstOrderArea hh x₀ hint0 hB₁ hdom1
  have hev : deriv (firstOrderArea h x₀) =ᶠ[𝓝 s₀] areaFirstDeriv h x₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs₀_mem] with s hs
    exact (hfirst s hs).deriv
  have hint1 : Integrable (fun y : Fin 2 → ℝ => nullDeriv F (edgePoint x₀ s₀ y)) volume :=
    hB₁.mono' (hF1s.continuous.comp (contDiff_edgePoint_y x₀ s₀).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hdom1 s₀ hs₀_mem y)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Ioo (s₀ - δ) (s₀ + δ))
    (F := fun τ y => nullDeriv F (edgePoint x₀ τ y))
    (F' := fun τ y => nullDeriv (nullDeriv F) (edgePoint x₀ τ y))
    (bound := B₂)
    (isOpen_Ioo.mem_nhds hs₀_mem)
    (Eventually.of_forall fun τ => (hF1s.continuous.comp (contDiff_edgePoint_y x₀ τ).continuous).aestronglyMeasurable)
    hint1
    (hF2s.continuous.comp (contDiff_edgePoint_y x₀ s₀).continuous).aestronglyMeasurable
    (Eventually.of_forall fun y τ hτ => by simpa [Real.norm_eq_abs] using hdom2 τ hτ y)
    hB₂
    (Eventually.of_forall fun y τ _ => hasDerivAt_comp_edgePoint (hF1s.differentiable (by simp) _))
  have hd2 : HasDerivAt (deriv (firstOrderArea h x₀)) (areaSecondDeriv h x₀ s₀) s₀ :=
    (hmain.2.const_mul (1 / 2)).congr_of_eventuallyEq hev
  exact ⟨hd2, hd2.deriv⟩

theorem integral_linRicci_null_eq_neg_second_deriv_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ} (hδ : 0 < δ)
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ B₂ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y)
    (hdom2 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)| ≤ B₂ y)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s₀ y)) stdNullVec stdNullVec))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s₀ y)| +
        |transverseDivField h 3 (edgePoint x₀ s₀ y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s₀ y)) stdNullVec stdNullVec =
    -deriv (deriv (firstOrderArea h x₀)) s₀ := by
  have hF2s : ContDiff ℝ ∞ (nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3))) :=
    smooth_nullDeriv (smooth_nullDeriv
      ((contDiff_of_smooth_univ hh 2 2).add (contDiff_of_smooth_univ hh 3 3)))
  have hs₀_mem : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s₀ y)) :=
    hB₂.mono' (hF2s.continuous.comp (contDiff_edgePoint_y x₀ s₀).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hdom2 s₀ hs₀_mem y)
  rw [(hasDerivAt_second_firstOrderArea hh x₀ hδ hint0 hB₁ hB₂ hdom1 hdom2).2]
  exact integral_linRicci_null_eq_neg_areaSecondDeriv hh hsymm x₀ s₀ hintRicci hintArea hdecay

end ConvergentAreaDifferentiation

section GaugeInvariance

private theorem hasCompactSupport_comp_edgePoint {f : (Fin 4 → ℝ) → ℝ}
    (hf : HasCompactSupport f) (x₀ : Fin 4 → ℝ) (s : ℝ) :
    HasCompactSupport (fun y : Fin 2 → ℝ => f (edgePoint x₀ s y)) := by
  obtain ⟨M, hM⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  have hsub : tsupport (fun y : Fin 2 → ℝ => f (edgePoint x₀ s y)) ⊆
      Metric.closedBall (0 : Fin 2 → ℝ) (max 0 M + ‖x₀‖) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have hy' : edgePoint x₀ s y ∈ tsupport f := subset_tsupport f hy
    have hle : ‖edgePoint x₀ s y‖ ≤ M := mem_closedBall_zero_iff.1 (hM hy')
    rw [mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (add_nonneg (le_max_left (0 : ℝ) M) (norm_nonneg x₀))]
    intro i
    fin_cases i
    · have h2 : |x₀ 2 + y 0| ≤ ‖edgePoint x₀ s y‖ := by
        simpa [Real.norm_eq_abs, edgePoint] using norm_le_pi_norm (edgePoint x₀ s y) 2
      have hx2 : |x₀ 2| ≤ ‖x₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ 2
      have : |y 0| ≤ |x₀ 2 + y 0| + |x₀ 2| := by
        simpa [add_sub_cancel_left] using abs_sub (x₀ 2 + y 0) (x₀ 2)
      rw [Real.norm_eq_abs]
      change |y 0| ≤ max 0 M + ‖x₀‖
      linarith [le_max_right (0 : ℝ) M]
    · have h3 : |x₀ 3 + y 1| ≤ ‖edgePoint x₀ s y‖ := by
        simpa [Real.norm_eq_abs, edgePoint] using norm_le_pi_norm (edgePoint x₀ s y) 3
      have hx3 : |x₀ 3| ≤ ‖x₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ 3
      have : |y 1| ≤ |x₀ 3 + y 1| + |x₀ 3| := by
        simpa [add_sub_cancel_left] using abs_sub (x₀ 3 + y 1) (x₀ 3)
      rw [Real.norm_eq_abs]
      change |y 1| ≤ max 0 M + ‖x₀‖
      linarith [le_max_right (0 : ℝ) M]
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) (max 0 M + ‖x₀‖)).of_isClosed_subset
    isClosed_closure hsub

private theorem hasCompactSupport_pd {f : (Fin 4 → ℝ) → ℝ}
    (hf : HasCompactSupport f) (c : Fin 4) :
    HasCompactSupport (pd c f) := by
  have hsub : tsupport (pd c f) ⊆ tsupport f := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hnot
    apply hx
    have hzero : f =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot) fun y hy =>
        image_eq_zero_of_notMem_tsupport hy
    rw [pd, hzero.fderiv_eq]; simp
  exact hf.of_isClosed_subset isClosed_closure hsub

private theorem hasCompactSupport_component {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hsupp : HasCompactSupport ξ) (a : Fin 4) :
    HasCompactSupport (fun x => ξ x a) :=
  hsupp.comp_left (g := fun v : Fin 4 → ℝ => v a) rfl

theorem firstOrderArea_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ) :
    firstOrderArea (pureGauge ξ) x₀ s = 0 := by
  let V₀ : (Fin 2 → ℝ) → ℝ := fun y => ξ (edgePoint x₀ s y) 2
  let V₁ : (Fin 2 → ℝ) → ℝ := fun y => ξ (edgePoint x₀ s y) 3
  have hV₀ : ContDiff ℝ 1 V₀ := ((hξ 2).comp (contDiff_edgePoint_y x₀ s)).of_le (by simp)
  have hV₁ : ContDiff ℝ 1 V₁ := ((hξ 3).comp (contDiff_edgePoint_y x₀ s)).of_le (by simp)
  have hcs0 : HasCompactSupport V₀ :=
    hasCompactSupport_comp_edgePoint (hasCompactSupport_component hsupp 2) x₀ s
  have hcs1 : HasCompactSupport V₁ :=
    hasCompactSupport_comp_edgePoint (hasCompactSupport_component hsupp 3) x₀ s
  have hdiv_cs : HasCompactSupport (fun y : Fin 2 → ℝ => pd 0 V₀ y + pd 1 V₁ y) := by
    have hp0 : HasCompactSupport (pd 0 V₀) := by
      refine hcs0.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ?_) isClosed_closure)
      by_contra hnot
      apply hy
      have hz : V₀ =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot) fun w hw =>
          image_eq_zero_of_notMem_tsupport hw
      rw [pd, hz.fderiv_eq]; simp
    have hp1 : HasCompactSupport (pd 1 V₁) := by
      refine hcs1.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ?_) isClosed_closure)
      by_contra hnot
      apply hy
      have hz : V₁ =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot) fun w hw =>
          image_eq_zero_of_notMem_tsupport hw
      rw [pd, hz.fderiv_eq]; simp
    exact hp0.add hp1
  have hdiv_cont : Continuous (fun y : Fin 2 → ℝ => pd 0 V₀ y + pd 1 V₁ y) :=
    ((hV₀.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hV₁.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdecay : Tendsto (fun y : Fin 2 → ℝ => ‖y‖ * (|V₀ y| + |V₁ y|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hcs0.isCompact.union hcs1.isCompact).compl_mem_cocompact] with y hy
    have h0 : V₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (Or.inl h)
    have h1 : V₁ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (Or.inr h)
    simp [h0, h1]
  have hzero : ∫ y : Fin 2 → ℝ, (pd 0 V₀ y + pd 1 V₁ y) = 0 :=
    integral_plane_div_eq_zero_of_littleO hV₀ hV₁ (hdiv_cont.integrable_of_hasCompactSupport hdiv_cs)
      hdecay
  unfold firstOrderArea
  have heq : (fun y : Fin 2 → ℝ => pureGauge ξ (edgePoint x₀ s y) 2 2 +
      pureGauge ξ (edgePoint x₀ s y) 3 3) =
      fun y => 2 * (pd 0 V₀ y + pd 1 V₁ y) := by
    ext y
    have hp0 := pd_comp_edgePoint (x₀ := x₀) (s := s) (y := y)
      ((hξ 2).differentiable (by simp) _) 0
    have hp1 := pd_comp_edgePoint (x₀ := x₀) (s := s) (y := y)
      ((hξ 3).differentiable (by simp) _) 1
    change pd 2 (fun z => ξ z 2) (edgePoint x₀ s y) + pd 2 (fun z => ξ z 2) (edgePoint x₀ s y) +
      (pd 3 (fun z => ξ z 3) (edgePoint x₀ s y) + pd 3 (fun z => ξ z 3) (edgePoint x₀ s y)) =
      2 * (pd 0 V₀ y + pd 1 V₁ y)
    rw [hp0, hp1]
    change _ = 2 * (pd 2 (fun z => ξ z 2) (edgePoint x₀ s y) + pd 3 (fun z => ξ z 3) (edgePoint x₀ s y))
    ring
  rw [heq, integral_const_mul, hzero]
  ring

theorem firstOrderArea_gaugeTransform
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hinth : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)) :
    firstOrderArea (gaugeTransform h ξ) x₀ s = firstOrderArea h x₀ s := by
  have hpg_int : Integrable (fun y : Fin 2 → ℝ =>
      pureGauge ξ (edgePoint x₀ s y) 2 2 + pureGauge ξ (edgePoint x₀ s y) 3 3) := by
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        pureGauge ξ (edgePoint x₀ s y) 2 2 + pureGauge ξ (edgePoint x₀ s y) 3 3) := by
      have c2 : Continuous (pd 2 (fun z => ξ z 2)) :=
        (contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 2).contDiffOn 2)).continuous
      have c3 : Continuous (pd 3 (fun z => ξ z 3)) :=
        (contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 3).contDiffOn 3)).continuous
      have heq : (fun y : Fin 2 → ℝ => pureGauge ξ (edgePoint x₀ s y) 2 2 +
          pureGauge ξ (edgePoint x₀ s y) 3 3) =
          fun y => 2 * pd 2 (fun z => ξ z 2) (edgePoint x₀ s y) +
            2 * pd 3 (fun z => ξ z 3) (edgePoint x₀ s y) := funext fun y => by
        simp only [pureGauge, Matrix.of_apply]; ring
      rw [heq]
      exact (continuous_const.mul (c2.comp (contDiff_edgePoint_y x₀ s).continuous)).add
        (continuous_const.mul (c3.comp (contDiff_edgePoint_y x₀ s).continuous))
    have hcs : HasCompactSupport (fun y : Fin 2 → ℝ =>
        pureGauge ξ (edgePoint x₀ s y) 2 2 + pureGauge ξ (edgePoint x₀ s y) 3 3) := by
      have h2 := hasCompactSupport_comp_edgePoint
        (hasCompactSupport_pd (hasCompactSupport_component hsupp 2) 2) x₀ s
      have h3 := hasCompactSupport_comp_edgePoint
        (hasCompactSupport_pd (hasCompactSupport_component hsupp 3) 3) x₀ s
      have heq : (fun y : Fin 2 → ℝ => pureGauge ξ (edgePoint x₀ s y) 2 2 +
          pureGauge ξ (edgePoint x₀ s y) 3 3) =
          fun y => (pd 2 (fun z => ξ z 2) (edgePoint x₀ s y) +
            pd 2 (fun z => ξ z 2) (edgePoint x₀ s y)) +
            (pd 3 (fun z => ξ z 3) (edgePoint x₀ s y) +
            pd 3 (fun z => ξ z 3) (edgePoint x₀ s y)) := rfl
      rw [heq]
      exact (h2.add h2).add (h3.add h3)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hzero := firstOrderArea_pureGauge_eq_zero hξ hsupp x₀ s
  unfold firstOrderArea at hzero ⊢
  have hsplit : (fun y : Fin 2 → ℝ => gaugeTransform h ξ (edgePoint x₀ s y) 2 2 +
      gaugeTransform h ξ (edgePoint x₀ s y) 3 3) =
      fun y => (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3) +
        (pureGauge ξ (edgePoint x₀ s y) 2 2 + pureGauge ξ (edgePoint x₀ s y) 3 3) := by
    ext y
    simp only [gaugeTransform, Matrix.add_apply]
    ring
  rw [hsplit, integral_add hinth hpg_int, mul_add, hzero, add_zero]

theorem areaSecondDeriv_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ) :
    areaSecondDeriv (pureGauge ξ) x₀ s = 0 := by
  let ξ' : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x a => nullDeriv (nullDeriv (fun z => ξ z a)) x
  have hξ' : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ' x a) := fun a =>
    smooth_nullDeriv (smooth_nullDeriv (hξ a))
  have hsupp' : HasCompactSupport ξ' := by
    have hcomp : ∀ a : Fin 4, HasCompactSupport (fun x => ξ' x a) := fun a => by
      have h1 : HasCompactSupport (nullDeriv (fun z => ξ z a)) :=
        (hasCompactSupport_pd (hasCompactSupport_component hsupp a) 0).add
          (hasCompactSupport_pd (hasCompactSupport_component hsupp a) 1)
      exact (hasCompactSupport_pd h1 0).add (hasCompactSupport_pd h1 1)
    have hsub : tsupport ξ' ⊆ ⋃ a : Fin 4, tsupport (fun x => ξ' x a) := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_iUnion_of_finite fun a => isClosed_closure)
      have hne : ∃ a : Fin 4, ξ' x a ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨a, ha⟩ := hne
      exact mem_iUnion.2 ⟨a, subset_tsupport _ ha⟩
    exact (isCompact_iUnion fun a => (hcomp a).isCompact).of_isClosed_subset isClosed_closure hsub
  have hcomm_nd : ∀ (a c : Fin 4) (x : Fin 4 → ℝ),
      nullDeriv (pd c (fun z => ξ z a)) x = pd c (nullDeriv (fun z => ξ z a)) x := fun a c x => by
    unfold nullDeriv
    have d0 := differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hξ a).contDiffOn 0) (mem_univ x)
    have d1 := differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hξ a).contDiffOn 1) (mem_univ x)
    rw [pd_add d0 d1 c, pd_comm isOpen_univ (hξ a).contDiffOn (mem_univ x) 0 c,
      pd_comm isOpen_univ (hξ a).contDiffOn (mem_univ x) 1 c]
  have hcomm_nd2 : ∀ (a c : Fin 4) (x : Fin 4 → ℝ),
      nullDeriv (nullDeriv (pd c (fun z => ξ z a))) x =
        pd c (nullDeriv (nullDeriv (fun z => ξ z a))) x := fun a c x => by
    have h1 : nullDeriv (pd c (fun z => ξ z a)) = pd c (nullDeriv (fun z => ξ z a)) :=
      funext fun z => hcomm_nd a c z
    rw [h1]
    have hns : ContDiff ℝ ∞ (nullDeriv (fun z => ξ z a)) := smooth_nullDeriv (hξ a)
    have d0 := differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hns.contDiffOn 0) (mem_univ x)
    have d1 := differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hns.contDiffOn 1) (mem_univ x)
    change pd 0 (pd c (nullDeriv (fun z => ξ z a))) x + pd 1 (pd c (nullDeriv (fun z => ξ z a))) x =
      pd c (fun y => pd 0 (nullDeriv (fun z => ξ z a)) y + pd 1 (nullDeriv (fun z => ξ z a)) y) x
    rw [pd_add d0 d1 c, pd_comm isOpen_univ hns.contDiffOn (mem_univ x) 0 c,
      pd_comm isOpen_univ hns.contDiffOn (mem_univ x) 1 c]
  have heq : (fun x : Fin 4 → ℝ =>
      nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) x) =
      fun x => pureGauge ξ' x 2 2 + pureGauge ξ' x 3 3 := by
    ext x
    have hf2 : ContDiff ℝ ∞ (pd 2 (fun z => ξ z 2)) :=
      contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 2).contDiffOn 2)
    have hf3 : ContDiff ℝ ∞ (pd 3 (fun z => ξ z 3)) :=
      contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 3).contDiffOn 3)
    have hfun : (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3) =
        fun z => (2 : ℝ) * pd 2 (fun w => ξ w 2) z + (2 : ℝ) * pd 3 (fun w => ξ w 3) z :=
      funext fun z => by simp only [pureGauge, Matrix.of_apply]; ring
    have hnd1 : nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3) =
        fun z => (2 : ℝ) * nullDeriv (pd 2 (fun w => ξ w 2)) z +
          (2 : ℝ) * nullDeriv (pd 3 (fun w => ξ w 3)) z := by
      ext z; rw [hfun]; unfold nullDeriv
      have d2 := hf2.differentiable (by simp) z
      have d3 := hf3.differentiable (by simp) z
      rw [pd_add (d2.const_mul 2) (d3.const_mul 2) 0, pd_const_mul 2 d2 0, pd_const_mul 2 d3 0,
        pd_add (d2.const_mul 2) (d3.const_mul 2) 1, pd_const_mul 2 d2 1, pd_const_mul 2 d3 1]
      ring
    rw [hnd1]
    have d2' := (smooth_nullDeriv hf2).differentiable (by simp) x
    have d3' := (smooth_nullDeriv hf3).differentiable (by simp) x
    change pd 0 (fun z => 2 * nullDeriv (pd 2 (fun w => ξ w 2)) z +
        2 * nullDeriv (pd 3 (fun w => ξ w 3)) z) x +
      pd 1 (fun z => 2 * nullDeriv (pd 2 (fun w => ξ w 2)) z +
        2 * nullDeriv (pd 3 (fun w => ξ w 3)) z) x = _
    rw [pd_add (d2'.const_mul 2) (d3'.const_mul 2) 0, pd_const_mul 2 d2' 0, pd_const_mul 2 d3' 0,
      pd_add (d2'.const_mul 2) (d3'.const_mul 2) 1, pd_const_mul 2 d2' 1, pd_const_mul 2 d3' 1]
    have hc2 : pd 0 (nullDeriv (pd 2 (fun w => ξ w 2))) x +
        pd 1 (nullDeriv (pd 2 (fun w => ξ w 2))) x =
        pd 2 (nullDeriv (nullDeriv (fun z => ξ z 2))) x := hcomm_nd2 2 2 x
    have hc3 : pd 0 (nullDeriv (pd 3 (fun w => ξ w 3))) x +
        pd 1 (nullDeriv (pd 3 (fun w => ξ w 3))) x =
        pd 3 (nullDeriv (nullDeriv (fun z => ξ z 3))) x := hcomm_nd2 3 3 x
    simp only [pureGauge, Matrix.of_apply, ξ']
    linarith
  have h0 := firstOrderArea_pureGauge_eq_zero hξ' hsupp' x₀ s
  unfold areaSecondDeriv
  unfold firstOrderArea at h0
  rw [← h0]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => congrFun heq (edgePoint x₀ s y))

theorem areaSecondDeriv_gaugeTransform
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hh : Smooth Set.univ h)
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hinth : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y))) :
    areaSecondDeriv (gaugeTransform h ξ) x₀ s = areaSecondDeriv h x₀ s := by
  have hF : ContDiff ℝ ∞ (fun z => h z 2 2 + h z 3 3) :=
    (contDiff_of_smooth_univ hh 2 2).add (contDiff_of_smooth_univ hh 3 3)
  have hG : ContDiff ℝ ∞ (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3) := by
    have c2 : ContDiff ℝ ∞ (pd 2 (fun z => ξ z 2)) :=
      contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 2).contDiffOn 2)
    have c3 : ContDiff ℝ ∞ (pd 3 (fun z => ξ z 3)) :=
      contDiffOn_univ.1 (smooth_pd isOpen_univ (hξ 3).contDiffOn 3)
    exact (c2.add c2).add (c3.add c3)
  have hsplit : ∀ x : Fin 4 → ℝ,
      nullDeriv (nullDeriv (fun z => gaugeTransform h ξ z 2 2 + gaugeTransform h ξ z 3 3)) x =
        nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) x +
        nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) x := by
    intro x
    have hfun : (fun z => gaugeTransform h ξ z 2 2 + gaugeTransform h ξ z 3 3) =
        fun z => (h z 2 2 + h z 3 3) + (pureGauge ξ z 2 2 + pureGauge ξ z 3 3) := by
      ext z; simp only [gaugeTransform, Matrix.add_apply]; ring
    have hnd1 : nullDeriv (fun z => gaugeTransform h ξ z 2 2 + gaugeTransform h ξ z 3 3) =
        fun z => nullDeriv (fun w => h w 2 2 + h w 3 3) z +
          nullDeriv (fun w => pureGauge ξ w 2 2 + pureGauge ξ w 3 3) z := by
      ext z; rw [hfun]; unfold nullDeriv
      have dF := hF.differentiable (by simp) z
      have dG := hG.differentiable (by simp) z
      rw [pd_add dF dG 0, pd_add dF dG 1]; ring
    rw [hnd1]
    have dF1 := (smooth_nullDeriv hF).differentiable (by simp) x
    have dG1 := (smooth_nullDeriv hG).differentiable (by simp) x
    change pd 0 (fun z => nullDeriv (fun w => h w 2 2 + h w 3 3) z +
        nullDeriv (fun w => pureGauge ξ w 2 2 + pureGauge ξ w 3 3) z) x +
      pd 1 (fun z => nullDeriv (fun w => h w 2 2 + h w 3 3) z +
        nullDeriv (fun w => pureGauge ξ w 2 2 + pureGauge ξ w 3 3) z) x =
      (pd 0 (nullDeriv (fun z => h z 2 2 + h z 3 3)) x +
        pd 1 (nullDeriv (fun z => h z 2 2 + h z 3 3)) x) +
      (pd 0 (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) x +
        pd 1 (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) x)
    rw [pd_add dF1 dG1 0, pd_add dF1 dG1 1]
    ring
  have hpg_int : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) (edgePoint x₀ s y)) := by
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) (edgePoint x₀ s y)) :=
      (smooth_nullDeriv (smooth_nullDeriv hG)).continuous.comp (contDiff_edgePoint_y x₀ s).continuous
    have hcs0 : HasCompactSupport (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3) := by
      have h2 := hasCompactSupport_pd (hasCompactSupport_component hsupp 2) 2
      have h3 := hasCompactSupport_pd (hasCompactSupport_component hsupp 3) 3
      exact (h2.add h2).add (h3.add h3)
    have hcs1 : HasCompactSupport (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) :=
      (hasCompactSupport_pd hcs0 0).add (hasCompactSupport_pd hcs0 1)
    have hcs2 : HasCompactSupport
        (nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3))) :=
      (hasCompactSupport_pd hcs1 0).add (hasCompactSupport_pd hcs1 1)
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_comp_edgePoint hcs2 x₀ s)
  have hzero := areaSecondDeriv_pureGauge_eq_zero hξ hsupp x₀ s
  unfold areaSecondDeriv at hzero ⊢
  have heq : (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => gaugeTransform h ξ z 2 2 + gaugeTransform h ξ z 3 3))
        (edgePoint x₀ s y)) =
      fun y => nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y) +
        nullDeriv (nullDeriv (fun z => pureGauge ξ z 2 2 + pureGauge ξ z 3 3)) (edgePoint x₀ s y) :=
    funext fun y => hsplit (edgePoint x₀ s y)
  rw [heq, integral_add hinth hpg_int, mul_add, hzero, add_zero]

theorem linRicci_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (pureGauge ξ) b d x = 0 := by
  have hpg_smooth : Smooth Set.univ (pureGauge ξ) := fun u v =>
    ((smooth_pd isOpen_univ (hξ v).contDiffOn u).add (smooth_pd isOpen_univ (hξ u).contDiffOn v))
  have hpd2 : ∀ (p q u v : Fin 4),
      pd p (pd q (fun z => pureGauge ξ z u v)) x =
        pd p (pd q (pd u (fun z => ξ z v))) x + pd p (pd q (pd v (fun z => ξ z u))) x := by
    intro p q u v
    have h1 : pd q (fun z => pureGauge ξ z u v) =
        fun z => pd q (pd u (fun w => ξ w v)) z + pd q (pd v (fun w => ξ w u)) z := by
      ext z
      have du := differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hξ v).contDiffOn u) (mem_univ z)
      have dv := differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ (hξ u).contDiffOn v) (mem_univ z)
      exact pd_add du dv q
    have d1 := differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hξ v).contDiffOn u) q) (mem_univ x)
    have d2 := differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ (smooth_pd isOpen_univ (hξ u).contDiffOn v) q) (mem_univ x)
    rw [h1, pd_add d1 d2 p]
  have hcomm12 : ∀ (p q r a : Fin 4),
      pd p (pd q (pd r (fun z => ξ z a))) x = pd q (pd p (pd r (fun z => ξ z a))) x :=
    fun p q r a => pd_comm isOpen_univ (smooth_pd isOpen_univ (hξ a).contDiffOn r) (mem_univ x) p q
  have hcomm23 : ∀ (p q r a : Fin 4),
      pd p (pd q (pd r (fun z => ξ z a))) x = pd p (pd r (pd q (fun z => ξ z a))) x :=
    fun p q r a => pd_congr isOpen_univ
      (fun y _ => pd_comm isOpen_univ (hξ a).contDiffOn (mem_univ y) q r) (mem_univ x) p
  unfold linRicci
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [linRiemann_formula isOpen_univ hpg_smooth (mem_univ x) a b a d,
    hpd2 a b d a, hpd2 a a d b, hpd2 d b a a, hpd2 d a a b]
  have e1 : pd a (pd b (pd d (fun z => ξ z a))) x = pd d (pd b (pd a (fun z => ξ z a))) x := by
    rw [hcomm23 a b d a, hcomm12 a d b a, hcomm23 d a b a]
  have e2 : pd a (pd b (pd a (fun z => ξ z d))) x = pd a (pd a (pd b (fun z => ξ z d))) x :=
    hcomm23 a b a d
  have e3 : pd a (pd a (pd d (fun z => ξ z b))) x = pd d (pd a (pd a (fun z => ξ z b))) x := by
    rw [hcomm23 a a d b, hcomm12 a d a b]
  have e4 : pd d (pd b (pd a (fun z => ξ z a))) x = pd d (pd a (pd b (fun z => ξ z a))) x :=
    hcomm23 d b a a
  rw [e1, e2, e3, e4]
  ring

end GaugeInvariance

section WitnessesAndControls

def smoothedNewtonianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 / Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

def expandingGaussianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 + (x 0 + x 1) + (x 0 + x 1) ^ 2) * Real.exp (-(x 2 ^ 2 + x 3 ^ 2))) •
    Matrix.of fun a b => if a = 2 ∧ b = 2 then 1 else 0

def invLinearDecayPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then
      x 0 * x 2 / (1 + x 2 ^ 2 + x 3 ^ 2)
    else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then
      x 0 * x 3 / (1 + x 2 ^ 2 + x 3 ^ 2)
    else 0

private def newtR2 (x : Fin 4 → ℝ) : ℝ := 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private def newtU (x : Fin 4 → ℝ) : ℝ := 2 / Real.sqrt (newtR2 x)

private theorem newtR2_ge_one (x : Fin 4 → ℝ) : 1 ≤ newtR2 x := by
  unfold newtR2
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

private theorem newtR2_pos (x : Fin 4 → ℝ) : 0 < newtR2 x := by
  linarith [newtR2_ge_one x]

private theorem contDiff_newtR2 : ContDiff ℝ ∞ newtR2 := by
  unfold newtR2
  have p1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 1) :=
    (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have p2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 2) :=
    (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have p3 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 3) :=
    (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.add (p1.pow 2)).add (p2.pow 2)).add (p3.pow 2)

private def newtR (x : Fin 4 → ℝ) : ℝ := Real.sqrt (newtR2 x)

private theorem contDiff_sqrt_newtR2 : ContDiff ℝ ∞ newtR :=
  contDiff_iff_contDiffAt.2 fun x =>
    (Real.contDiffAt_sqrt (newtR2_pos x).ne').comp x contDiff_newtR2.contDiffAt

private theorem contDiff_newtU : ContDiff ℝ ∞ newtU :=
  contDiff_const.div contDiff_sqrt_newtR2 fun x => (Real.sqrt_pos.2 (newtR2_pos x)).ne'

private theorem hasDerivAt_newtR2_line (c : Fin 4) (x : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => newtR2 (x + t • Pi.single c 1)) (if c = 0 then 0 else 2 * x c) 0 := by
  let e : Fin 4 → ℝ := Pi.single c (1 : ℝ)
  have heq : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (x + t • e) i ^ 2)
      (if i = c then 2 * x i else 0) 0 := fun i => by
    by_cases h : i = c
    · subst h
      have h1 : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x i)).fun_add (hasDerivAt_id 0)
      have h2 := h1.fun_pow 2
      have hfun : (fun t : ℝ => (x + t • e) i ^ 2) = fun t => (x i + t) ^ 2 := by
        ext t; simp [e]
      rw [hfun]
      simp only [↓reduceIte]
      simpa using h2
    · have hfun : (fun t : ℝ => (x + t • e) i ^ 2) = fun _ => x i ^ 2 := by
        ext t; simp [e, Pi.single_eq_of_ne h]
      rw [hfun]
      simp only [h, ↓reduceIte]
      exact hasDerivAt_const 0 (x i ^ 2)
  have hsum := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (heq 1)).fun_add (heq 2)).fun_add (heq 3)
  have hderiv : ((0 + (if (1 : Fin 4) = c then 2 * x 1 else 0)) +
      (if (2 : Fin 4) = c then 2 * x 2 else 0)) +
      (if (3 : Fin 4) = c then 2 * x 3 else 0) = if c = 0 then 0 else 2 * x c := by
    fin_cases c <;> simp
  rw [hderiv] at hsum
  exact hsum

private def newtUGrad (c : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if c = 0 then 0 else -2 * x c / (newtR2 x * Real.sqrt (newtR2 x))

private theorem pd_newtU (c : Fin 4) (x : Fin 4 → ℝ) :
    pd c newtU x = newtUGrad c x := by
  unfold newtUGrad
  rw [pd_eq_deriv_line (contDiff_newtU.differentiable (by simp) x) c]
  have hr := hasDerivAt_newtR2_line c x
  have hpos : 0 < newtR2 x := newtR2_pos x
  have hs0 : Real.sqrt (newtR2 x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (newtR2 (x + t • Pi.single c 1)))
      ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x))) 0 := by
    have h0 : newtR2 (x + (0 : ℝ) • Pi.single c 1) = newtR2 x := by simp
    have h := (Real.hasDerivAt_sqrt (by rw [h0]; exact hpos.ne')).comp 0 hr
    rw [h0] at h
    rw [show 1 / (2 * Real.sqrt (newtR2 x)) * (if c = 0 then 0 else 2 * x c) =
        (if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)) by ring] at h
    exact h
  have hdiv : HasDerivAt (fun t : ℝ => 2 / Real.sqrt (newtR2 (x + t • Pi.single c 1)))
      (-(2 * ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)))) /
        (Real.sqrt (newtR2 x)) ^ 2) 0 := by
    have h0 : Real.sqrt (newtR2 (x + (0 : ℝ) • Pi.single c 1)) = Real.sqrt (newtR2 x) := by simp
    have h := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div hsq (by rw [h0]; exact hs0)
    rw [h0] at h
    rw [show (0 * Real.sqrt (newtR2 x) - 2 * ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)))) /
        Real.sqrt (newtR2 x) ^ 2 =
        -(2 * ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)))) /
          Real.sqrt (newtR2 x) ^ 2 by ring] at h
    exact h
  rw [show (fun t : ℝ => newtU (x + t • Pi.single c 1)) =
      fun t => 2 / Real.sqrt (newtR2 (x + t • Pi.single c 1)) from rfl, hdiv.deriv,
    Real.sq_sqrt hpos.le]
  split_ifs with hc
  · simp
  · field_simp

private def newtUHess (c d : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if d = 0 ∨ c = 0 then 0
  else (if c = d then -2 / (newtR2 x * Real.sqrt (newtR2 x)) else 0) +
    6 * x c * x d / (newtR2 x ^ 2 * Real.sqrt (newtR2 x))

private theorem pd_pd_newtU (c d : Fin 4) (x : Fin 4 → ℝ) :
    pd c (pd d newtU) x = newtUHess c d x := by
  unfold newtUHess
  have hpd_eq : pd d newtU = fun z =>
      if d = 0 then 0 else -2 * z d / (newtR2 z * Real.sqrt (newtR2 z)) :=
    funext fun z => by rw [pd_newtU, newtUGrad]
  by_cases hd0 : d = 0
  · subst hd0
    have hz : pd 0 newtU = fun _ => 0 := by rw [hpd_eq]; ext z; simp
    rw [hz, pd_const]
    simp
  · have hf : pd d newtU = fun z => -2 * z d / (newtR2 z * Real.sqrt (newtR2 z)) := by
      rw [hpd_eq]; ext z; simp [hd0]
    have hdiff : DifferentiableAt ℝ (pd d newtU) x :=
      differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ contDiff_newtU.contDiffOn d) (mem_univ x)
    rw [pd_eq_deriv_line hdiff c, hf]
    let e : Fin 4 → ℝ := Pi.single c (1 : ℝ)
    have hpos : 0 < newtR2 x := newtR2_pos x
    have hs0 : Real.sqrt (newtR2 x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h0r : newtR2 (x + (0 : ℝ) • e) = newtR2 x := by simp
    have hnum : HasDerivAt (fun t : ℝ => -2 * (x + t • e) d)
        (if d = c then -2 else 0) 0 := by
      by_cases hdc : d = c
      · subst hdc
        have hfun : (fun t : ℝ => -2 * (x + t • e) d) = fun t => -2 * (x d + t) := by
          ext t; simp [e]
        rw [hfun]
        simp only [↓reduceIte]
        have h1 := ((hasDerivAt_const (0 : ℝ) (x d)).fun_add (hasDerivAt_id 0)).const_mul (-2)
        simpa using h1
      · have hfun : (fun t : ℝ => -2 * (x + t • e) d) = fun _ => -2 * x d := by
          ext t; simp [e, Pi.single_eq_of_ne hdc]
        rw [hfun]
        simp only [hdc, ↓reduceIte]
        exact hasDerivAt_const 0 (-2 * x d)
    have hr : HasDerivAt (fun t : ℝ => newtR2 (x + t • e)) (if c = 0 then 0 else 2 * x c) 0 :=
      hasDerivAt_newtR2_line c x
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (newtR2 (x + t • e)))
        ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x))) 0 := by
      have h := (Real.hasDerivAt_sqrt (by rw [h0r]; exact hpos.ne')).comp 0 hr
      rw [h0r] at h
      rw [show 1 / (2 * Real.sqrt (newtR2 x)) * (if c = 0 then 0 else 2 * x c) =
          (if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)) by ring] at h
      exact h
    have hden : HasDerivAt (fun t : ℝ => newtR2 (x + t • e) *
        Real.sqrt (newtR2 (x + t • e)))
        ((if c = 0 then 0 else 2 * x c) * Real.sqrt (newtR2 x) +
          newtR2 x * ((if c = 0 then 0 else 2 * x c) / (2 * Real.sqrt (newtR2 x)))) 0 := by
      have h := hr.fun_mul hsq
      rw [h0r] at h
      exact h
    have hdiv := hnum.fun_div hden (by rw [h0r]; exact mul_ne_zero hpos.ne' hs0)
    change deriv (fun t : ℝ => -2 * (x + t • e) d / (newtR2 (x + t • e) * Real.sqrt (newtR2 (x + t • e)))) 0 = _
    rw [hdiv.deriv]
    simp only [zero_smul, add_zero]
    by_cases hc0 : c = 0
    · subst hc0
      have hdc : d ≠ 0 := hd0
      simp [hdc]
    · simp only [hd0, hc0, or_self, ↓reduceIte]
      have hsq_r2 : Real.sqrt (newtR2 x) ^ 2 = newtR2 x := Real.sq_sqrt hpos.le
      by_cases hcd : c = d
      · subst hcd
        simp only [↓reduceIte]
        field_simp
        rw [hsq_r2]
        ring
      · have hdc : d ≠ c := Ne.symm hcd
        simp only [hdc, hcd, ↓reduceIte]
        field_simp
        rw [hsq_r2]
        ring

private theorem smoothedNewtonian_smooth : Smooth Set.univ smoothedNewtonianPerturbation := by
  intro a b
  have heq : (fun x => smoothedNewtonianPerturbation x a b) =
      fun x => newtU x * (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := rfl
  rw [heq]
  exact (contDiff_newtU.mul contDiff_const).contDiffOn

private theorem smoothedNewtonian_symm (x : Fin 4 → ℝ) :
    (smoothedNewtonianPerturbation x)ᵀ = smoothedNewtonianPerturbation x := by
  simp [smoothedNewtonianPerturbation]

private def newtRicciVal (b d : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if b = d then 3 / (newtR2 x ^ 2 * Real.sqrt (newtR2 x)) else 0

private theorem linRicci_smoothedNewtonian (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci smoothedNewtonianPerturbation b d x = newtRicciVal b d x := by
  unfold newtRicciVal
  have htr : ∀ z : Fin 4 → ℝ, metricTraceFlat smoothedNewtonianPerturbation z = 2 * newtU z := by
    intro z
    rw [metricTraceFlat_eq_diag]
    simp only [Fin.sum_univ_four, smoothedNewtonianPerturbation, newtU, newtR2,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
      minkowskiDiag]
    norm_num
    ring
  have htrev : ∀ (z : Fin 4 → ℝ) (a μ : Fin 4), traceReversed smoothedNewtonianPerturbation z a μ =
      if a = 0 ∧ μ = 0 then 2 * newtU z else 0 := fun z a μ => by
    simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htr z,
      smoothedNewtonianPerturbation, newtU, newtR2]
    fin_cases a <;> fin_cases μ <;> simp [minkowskiMat, minkowskiDiag]
    ring
  have hharm : ∀ (z : Fin 4 → ℝ) (μ : Fin 4), lorenzDiv smoothedNewtonianPerturbation μ z = 0 := fun z μ => by
    rw [lorenzDiv_eq_diag]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hμ0 : μ = 0
      · subst hμ0
        have heq : (fun y => traceReversed smoothedNewtonianPerturbation y 0 0) =
            fun y => 2 * newtU y := funext fun y => by rw [htrev]; simp
        rw [heq, pd_const_mul 2 (contDiff_newtU.differentiable (by simp) z) 0, pd_newtU 0 z,
          newtUGrad]
        simp
      · have heq : (fun y => traceReversed smoothedNewtonianPerturbation y 0 μ) = fun _ => 0 :=
          funext fun y => by rw [htrev]; simp [hμ0]
        rw [heq, pd_const, mul_zero]
    · have heq : (fun y => traceReversed smoothedNewtonianPerturbation y a μ) = fun _ => 0 :=
        funext fun y => by rw [htrev]; simp [ha0]
      rw [heq, pd_const, mul_zero]
  have hpd_harm : ∀ a μ : Fin 4, pd a (lorenzDiv smoothedNewtonianPerturbation μ) x = 0 := fun a μ => by
    rw [show lorenzDiv smoothedNewtonianPerturbation μ = fun _ => 0 from funext fun z => hharm z μ,
      pd_const]
  rw [linRicci_eq_dalembertian_add_lorenz isOpen_univ smoothedNewtonian_smooth
    (fun y _ => smoothedNewtonian_symm y) (mem_univ x) b d, hpd_harm, hpd_harm]
  simp only [add_zero, mul_zero]
  by_cases hbd : b = d
  · subst hbd
    simp only [↓reduceIte]
    have hfun : (fun y => smoothedNewtonianPerturbation y b b) = newtU := by
      ext y; simp [smoothedNewtonianPerturbation, newtU, newtR2]
    rw [hfun]
    unfold flatDalembertian
    simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag, pd_pd_newtU,
      newtUHess]
    norm_num
    have hpos : 0 < newtR2 x := newtR2_pos x
    have hs0 : Real.sqrt (newtR2 x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hr2 : newtR2 x = 1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := rfl
    field_simp
    nlinarith [hr2]
  · simp only [hbd, ↓reduceIte]
    have hfun : (fun y => smoothedNewtonianPerturbation y b d) = fun _ => 0 := by
      ext y; simp [smoothedNewtonianPerturbation, hbd]
    rw [hfun]
    unfold flatDalembertian
    have hz : ∀ a : Fin 4, pd a (pd a (fun _ : Fin 4 → ℝ => (0 : ℝ))) x = 0 := fun a => by
      have : pd a (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => pd_const 0 a
      rw [this, pd_const]
    simp [hz]

private theorem spatial_sq_lower_bound (a b : Fin 4 → ℝ) :
    1 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 ≤
      (2 + 4 * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2)) * newtR2 (a + b) := by
  unfold newtR2
  simp only [Pi.add_apply]
  have h1 : a 1 ^ 2 ≤ 2 * (a 1 + b 1) ^ 2 + 2 * b 1 ^ 2 := by nlinarith [sq_nonneg (a 1 + 2 * b 1)]
  have h2 : a 2 ^ 2 ≤ 2 * (a 2 + b 2) ^ 2 + 2 * b 2 ^ 2 := by nlinarith [sq_nonneg (a 2 + 2 * b 2)]
  have h3 : a 3 ^ 2 ≤ 2 * (a 3 + b 3) ^ 2 + 2 * b 3 ^ 2 := by nlinarith [sq_nonneg (a 3 + 2 * b 3)]
  have hsum : a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 ≤
      2 * ((a 1 + b 1) ^ 2 + (a 2 + b 2) ^ 2 + (a 3 + b 3) ^ 2) +
        2 * (b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) := by linarith
  nlinarith [sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2), sq_nonneg (a 3 + b 3),
    sq_nonneg (b 1), sq_nonneg (b 2), sq_nonneg (b 3)]

private theorem smoothedNewtonian_plane_decay (g : PoincareCover) (s : ℝ) :
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => smoothedNewtonianPerturbation z a b) (poincareEdgeParam g s y)| ≤
        C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => smoothedNewtonianPerturbation z a b)) (poincareEdgeParam g s y)| ≤
        C / (1 + ‖y‖) ^ 3 := by
  let Λ := sl2c_to_lorentz g.2
  let w₀ : Fin 4 → ℝ := Λ.val *ᵥ ![s, s, 0, 0] + g.1
  let K : ℝ := 4 + 8 * (w₀ 1 ^ 2 + w₀ 2 ^ 2 + w₀ 3 ^ 2)
  have hKpos : 0 < K := by
    dsimp only [K]; nlinarith [sq_nonneg (w₀ 1), sq_nonneg (w₀ 2), sq_nonneg (w₀ 3)]
  have hK_ge : ∀ y : Fin 2 → ℝ, (1 + ‖y‖) ^ 2 ≤ K * newtR2 (poincareEdgeParam g s y) := by
    intro y
    let a : Fin 4 → ℝ := Λ.val *ᵥ stdEdgeParam 0 y
    have hdecomp : poincareEdgeParam g s y = a + w₀ := by
      have hvec : stdEdgeParam s y = stdEdgeParam 0 y + ![s, s, 0, 0] := by
        ext i; fin_cases i <;> simp [stdEdgeParam]
      change Λ.val *ᵥ stdEdgeParam s y + g.1 = Λ.val *ᵥ stdEdgeParam 0 y + (Λ.val *ᵥ ![s, s, 0, 0] + g.1)
      rw [hvec, Matrix.mulVec_add, add_assoc]
    have ha_sq : y 0 ^ 2 + y 1 ^ 2 ≤ a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
      have h := lorentz_spatial_sq_stdEdge Λ 0 y
      dsimp only at h
      change y 0 ^ 2 + y 1 ^ 2 ≤ a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2
      nlinarith [sq_nonneg (a 0)]
    have hnorm_sq : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
    have h1y : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖y‖)]
    have hsp := spatial_sq_lower_bound a w₀
    rw [← hdecomp] at hsp
    have : K = 2 * (2 + 4 * (w₀ 1 ^ 2 + w₀ 2 ^ 2 + w₀ 3 ^ 2)) := by dsimp only [K]; ring
    nlinarith [newtR2_pos (poincareEdgeParam g s y)]
  refine ⟨8 * K * Real.sqrt K, fun y a b c d => ?_⟩
  let w := poincareEdgeParam g s y
  have hr2_pos : 0 < newtR2 w := newtR2_pos w
  have hsr_pos : 0 < Real.sqrt (newtR2 w) := Real.sqrt_pos.2 hr2_pos
  have hK_le : 1 ≤ K := by
    dsimp only [K]; nlinarith [sq_nonneg (w₀ 1), sq_nonneg (w₀ 2), sq_nonneg (w₀ 3)]
  have hsqrtK_ge : 1 ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK_le
  have h1y_le : 1 + ‖y‖ ≤ Real.sqrt K * Real.sqrt (newtR2 w) := by
    have hsq : (1 + ‖y‖) ^ 2 ≤ (Real.sqrt K * Real.sqrt (newtR2 w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKpos.le, Real.sq_sqrt hr2_pos.le]
      exact hK_ge y
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + ‖y‖),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg K) hsr_pos.le)]
    exact Real.sqrt_le_sqrt hsq
  have hxc_le : ∀ i : Fin 4, i ≠ 0 → |w i| ≤ Real.sqrt (newtR2 w) := fun i hi => by
    have hsq : w i ^ 2 ≤ newtR2 w := by
      unfold newtR2
      fin_cases i
      · exact absurd rfl hi
      · change w 1 ^ 2 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2; linarith [sq_nonneg (w 2), sq_nonneg (w 3)]
      · change w 2 ^ 2 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2; linarith [sq_nonneg (w 1), sq_nonneg (w 3)]
      · change w 3 ^ 2 ≤ 1 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2; linarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hpd1_u : |pd c newtU w| ≤ 2 / newtR2 w := by
    rw [pd_newtU, newtUGrad]
    split_ifs with hc0
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (mul_pos hr2_pos hsr_pos), div_le_div_iff₀ (mul_pos hr2_pos hsr_pos) hr2_pos]
      have hx := hxc_le c hc0
      nlinarith
  have hpd2_u : |pd c (pd d newtU) w| ≤ 8 / (newtR2 w * Real.sqrt (newtR2 w)) := by
    rw [pd_pd_newtU, newtUHess]
    by_cases h0 : d = 0 ∨ c = 0
    · simp only [h0, ↓reduceIte, abs_zero]; positivity
    · simp only [h0, ↓reduceIte]
      push Not at h0
      have h2 : |6 * w c * w d / (newtR2 w ^ 2 * Real.sqrt (newtR2 w))| ≤
          6 / (newtR2 w * Real.sqrt (newtR2 w)) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_pos (mul_pos (sq_pos_of_pos hr2_pos) hsr_pos),
          div_le_div_iff₀ (mul_pos (sq_pos_of_pos hr2_pos) hsr_pos) (mul_pos hr2_pos hsr_pos)]
        have hmul : |w c| * |w d| ≤ newtR2 w := by
          have hc := hxc_le c h0.2; have hd := hxc_le d h0.1
          calc |w c| * |w d| ≤ Real.sqrt (newtR2 w) * Real.sqrt (newtR2 w) :=
                mul_le_mul hc hd (abs_nonneg _) hsr_pos.le
            _ = newtR2 w := Real.mul_self_sqrt hr2_pos.le
        nlinarith [mul_pos hr2_pos hsr_pos]
      have hsum : 2 / (newtR2 w * Real.sqrt (newtR2 w)) + 6 / (newtR2 w * Real.sqrt (newtR2 w)) =
          8 / (newtR2 w * Real.sqrt (newtR2 w)) := by ring
      by_cases hcd : c = d
      · simp only [hcd, ↓reduceIte]
        have h1 : |-2 / (newtR2 w * Real.sqrt (newtR2 w))| = 2 / (newtR2 w * Real.sqrt (newtR2 w)) := by
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (mul_pos hr2_pos hsr_pos)]
        have htri := abs_add_le (-2 / (newtR2 w * Real.sqrt (newtR2 w)))
          (6 * w d * w d / (newtR2 w ^ 2 * Real.sqrt (newtR2 w)))
        rw [hcd] at h2
        linarith
      · simp only [hcd, ↓reduceIte, zero_add]
        have hnonneg : 0 ≤ 2 / (newtR2 w * Real.sqrt (newtR2 w)) := by positivity
        linarith
  constructor
  · by_cases hab : a = b
    · subst hab
      have heq : (fun z => smoothedNewtonianPerturbation z a a) = newtU := by
        ext z; simp [smoothedNewtonianPerturbation, newtU, newtR2]
      rw [heq]
      refine hpd1_u.trans ?_
      rw [div_le_div_iff₀ hr2_pos (by positivity)]
      have hsq : (1 + ‖y‖) ^ 2 ≤ K * newtR2 w := hK_ge y
      nlinarith [hKpos, hsqrtK_ge, hr2_pos]
    · have heq : (fun z => smoothedNewtonianPerturbation z a b) = fun _ => 0 := by
        ext z; simp [smoothedNewtonianPerturbation, hab]
      rw [heq, pd_const, abs_zero]
      positivity
  · by_cases hab : a = b
    · subst hab
      have heq : (fun z => smoothedNewtonianPerturbation z a a) = newtU := by
        ext z; simp [smoothedNewtonianPerturbation, newtU, newtR2]
      rw [heq]
      refine hpd2_u.trans ?_
      rw [div_le_div_iff₀ (mul_pos hr2_pos hsr_pos) (by positivity)]
      have hcube : (1 + ‖y‖) ^ 3 ≤ K * Real.sqrt K * (newtR2 w * Real.sqrt (newtR2 w)) := by
        calc (1 + ‖y‖) ^ 3 = (1 + ‖y‖) ^ 2 * (1 + ‖y‖) := by ring
          _ ≤ (K * newtR2 w) * (Real.sqrt K * Real.sqrt (newtR2 w)) :=
              mul_le_mul (hK_ge y) h1y_le (by positivity) (by positivity)
          _ = K * Real.sqrt K * (newtR2 w * Real.sqrt (newtR2 w)) := by ring
      linarith
    · have heq : (fun z => smoothedNewtonianPerturbation z a b) = fun _ => 0 := by
        ext z; simp [smoothedNewtonianPerturbation, hab]
      have h0 : pd d (fun z => smoothedNewtonianPerturbation z a b) = fun _ => 0 := by
        rw [heq]; ext z; exact pd_const 0 d
      rw [h0, pd_const, abs_zero]
      positivity

private theorem smoothedNewtonian_ricci_integrable (g : PoincareCover) :
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix smoothedNewtonianPerturbation (poincareEdgeParam g z.1 z.2))
        (poincareNullDir g) (poincareNullDir g)) := by
  let Λ := sl2c_to_lorentz g.2
  let k := poincareNullDir g
  have hquad_eq : ∀ z : ℝ × (Fin 2 → ℝ),
      quad (linRicciMatrix smoothedNewtonianPerturbation (poincareEdgeParam g z.1 z.2)) k k =
        (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) *
          (3 / (newtR2 (poincareEdgeParam g z.1 z.2) ^ 2 *
            Real.sqrt (newtR2 (poincareEdgeParam g z.1 z.2)))) := by
    intro z
    have hdiag : linRicciMatrix smoothedNewtonianPerturbation (poincareEdgeParam g z.1 z.2) =
        (3 / (newtR2 (poincareEdgeParam g z.1 z.2) ^ 2 *
          Real.sqrt (newtR2 (poincareEdgeParam g z.1 z.2)))) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext b d
      simp only [linRicciMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, linRicci_smoothedNewtonian, newtRicciVal]
      split_ifs <;> ring
    rw [hdiag]
    simp only [quad, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
      mul_zero, zero_mul, mul_one, add_zero, zero_add]
    ring
  let α : ℝ := Λ.val 0 0 + Λ.val 0 1
  have hα : 0 < α := lorentz_col0_sum_pos Λ
  let L : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun z => (α * z.1 + Λ.val 0 2 * z.2 0 + Λ.val 0 3 * z.2 1, z.2)
      invFun := fun z => ((z.1 - Λ.val 0 2 * z.2 0 - Λ.val 0 3 * z.2 1) / α, z.2)
      map_add' := fun u v => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring) rfl
      map_smul' := fun r v => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) rfl
      left_inv := fun z => Prod.ext (by field_simp [hα.ne']; ring) rfl
      right_inv := fun z => Prod.ext (by field_simp [hα.ne']; ring) rfl }
  let Lc : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] (ℝ × (Fin 2 → ℝ)) := L.toContinuousLinearEquiv
  let C_L : ℝ := max 1 ‖(Lc.symm : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × (Fin 2 → ℝ)))‖
  have hCL_pos : 0 < C_L := by positivity
  have hnorm_L : ∀ z : ℝ × (Fin 2 → ℝ), ‖z‖ ≤ C_L * ‖Lc z‖ := fun z => by
    have h1 : ‖Lc.symm (Lc z)‖ ≤ ‖(Lc.symm : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × (Fin 2 → ℝ)))‖ * ‖Lc z‖ :=
      ContinuousLinearMap.le_opNorm _ (Lc z)
    rw [Lc.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let B_g : ℝ := 2 + 4 * (g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2)
  have hBg_pos : 0 < B_g := by
    dsimp only [B_g]; nlinarith [sq_nonneg (g.1 1), sq_nonneg (g.1 2), sq_nonneg (g.1 3)]
  let K_g : ℝ := 2 * C_L ^ 2 * B_g
  have hKg_pos : 0 < K_g := by positivity
  have hKg_ge : ∀ z : ℝ × (Fin 2 → ℝ), (1 + ‖z‖) ^ 2 ≤ K_g * newtR2 (poincareEdgeParam g z.1 z.2) := by
    intro z
    let u : Fin 4 → ℝ := Λ.val *ᵥ stdEdgeParam z.1 z.2
    have hu0 : u 0 = (Lc z).1 := by
      change (Λ.val *ᵥ stdEdgeParam z.1 z.2) 0 = α * z.1 + Λ.val 0 2 * z.2 0 + Λ.val 0 3 * z.2 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        stdEdgeParam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, α]
      ring
    have hu_sp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = (Lc z).1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 := by
      rw [← hu0]; exact lorentz_spatial_sq_stdEdge Λ z.1 z.2
    have hLz_sq : ‖Lc z‖ ^ 2 ≤ (Lc z).1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2 := by
      have hy_sq : ‖z.2‖ ^ 2 ≤ z.2 0 ^ 2 + z.2 1 ^ 2 := norm_fin2_sq_le z.2
      have hmax : ‖Lc z‖ = max |(Lc z).1| ‖z.2‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; rfl
      rw [hmax]
      rcases max_cases |(Lc z).1| ‖z.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · rw [sq_abs]; linarith [sq_nonneg (z.2 0), sq_nonneg (z.2 1)]
      · linarith [sq_nonneg (Lc z).1]
    have hsp := spatial_sq_lower_bound u g.1
    have hCL1 : 1 ≤ C_L ^ 2 := by
      have : 1 ≤ C_L := le_max_left _ _
      nlinarith
    have hz_sq : 1 + ‖z‖ ^ 2 ≤ C_L ^ 2 * (1 + ‖Lc z‖ ^ 2) := by
      have h1 : ‖z‖ ^ 2 ≤ C_L ^ 2 * ‖Lc z‖ ^ 2 := by
        have := hnorm_L z
        nlinarith [norm_nonneg z, norm_nonneg (Lc z)]
      nlinarith
    have h1z : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    change (1 + ‖z‖) ^ 2 ≤ K_g * newtR2 (u + g.1)
    dsimp only [K_g, B_g] at hsp ⊢
    nlinarith [newtR2_pos (u + g.1)]
  have hint1d : Integrable (fun s : ℝ => 1 / (1 + |s|) ^ 2) volume := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine h.congr (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  have hint5 : Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      (1 / (1 + |z.1|) ^ 2) * (1 / (1 + ‖z.2‖) ^ 3)) volume :=
    hint1d.mul_prod integrable_inv_one_add_norm_cube
  let M_ric : ℝ := 3 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) * (K_g ^ 2 * Real.sqrt K_g)
  have hcont_f : Continuous (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix smoothedNewtonianPerturbation (poincareEdgeParam g z.1 z.2)) k k) := by
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (linRicciMatrix smoothedNewtonianPerturbation (poincareEdgeParam g z.1 z.2)) k k) =
        fun z => (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) *
          (3 / (newtR2 (poincareEdgeParam g z.1 z.2) ^ 2 *
            Real.sqrt (newtR2 (poincareEdgeParam g z.1 z.2)))) := funext hquad_eq
    rw [heq]
    have hparam : Continuous (fun z : ℝ × (Fin 2 → ℝ) => poincareEdgeParam g z.1 z.2) := by
      have hstd : Continuous (fun z : ℝ × (Fin 2 → ℝ) => stdEdgeParam z.1 z.2) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst
          · exact (continuous_apply 0).comp continuous_snd
          · exact (continuous_apply 1).comp continuous_snd
      exact ((Matrix.mulVecLin Λ.val).toContinuousLinearMap.continuous.comp hstd).add continuous_const
    have hr2c : Continuous (fun z : ℝ × (Fin 2 → ℝ) => newtR2 (poincareEdgeParam g z.1 z.2)) :=
      contDiff_newtR2.continuous.comp hparam
    exact continuous_const.mul (continuous_const.div
      ((hr2c.pow 2).mul (Real.continuous_sqrt.comp hr2c))
      (fun z => mul_ne_zero (pow_ne_zero 2 (newtR2_pos (poincareEdgeParam g z.1 z.2)).ne')
        (Real.sqrt_pos.2 (newtR2_pos (poincareEdgeParam g z.1 z.2))).ne'))
  refine (hint5.const_mul M_ric).mono' hcont_f.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [hquad_eq z, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let w := poincareEdgeParam g z.1 z.2
  have hr2_pos : 0 < newtR2 w := newtR2_pos w
  have hsr_pos : 0 < Real.sqrt (newtR2 w) := Real.sqrt_pos.2 hr2_pos
  have h1z_le : 1 + ‖z‖ ≤ Real.sqrt K_g * Real.sqrt (newtR2 w) := by
    have hsq : (1 + ‖z‖) ^ 2 ≤ (Real.sqrt K_g * Real.sqrt (newtR2 w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKg_pos.le, Real.sq_sqrt hr2_pos.le]
      exact hKg_ge z
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + ‖z‖),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg K_g) hsr_pos.le)]
    exact Real.sqrt_le_sqrt hsq
  have hpow5 : (1 + ‖z‖) ^ 5 ≤ (K_g ^ 2 * Real.sqrt K_g) * (newtR2 w ^ 2 * Real.sqrt (newtR2 w)) := by
    calc (1 + ‖z‖) ^ 5 = ((1 + ‖z‖) ^ 2) ^ 2 * (1 + ‖z‖) := by ring
      _ ≤ (K_g * newtR2 w) ^ 2 * (Real.sqrt K_g * Real.sqrt (newtR2 w)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (hKg_ge z) 2) h1z_le
            (by positivity) (by positivity)
      _ = (K_g ^ 2 * Real.sqrt K_g) * (newtR2 w ^ 2 * Real.sqrt (newtR2 w)) := by ring
  have hprod_le : (1 + |z.1|) ^ 2 * (1 + ‖z.2‖) ^ 3 ≤ (1 + ‖z‖) ^ 5 := by
    have h1 : 1 + |z.1| ≤ 1 + ‖z‖ := by
      have := norm_fst_le z; rw [Real.norm_eq_abs] at this; linarith
    have h2 : 1 + ‖z.2‖ ≤ 1 + ‖z‖ := by linarith [norm_snd_le z]
    calc (1 + |z.1|) ^ 2 * (1 + ‖z.2‖) ^ 3
        ≤ (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
            (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (by positivity)
      _ = (1 + ‖z‖) ^ 5 := by ring
  have hinv : 1 / (newtR2 w ^ 2 * Real.sqrt (newtR2 w)) ≤
      (K_g ^ 2 * Real.sqrt K_g) * ((1 / (1 + |z.1|) ^ 2) * (1 / (1 + ‖z.2‖) ^ 3)) := by
    have hden_pos : 0 < (1 + |z.1|) ^ 2 * (1 + ‖z.2‖) ^ 3 := by positivity
    rw [one_div_mul_one_div, mul_one_div,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos hr2_pos) hsr_pos) hden_pos]
    linarith
  dsimp only [M_ric]
  have hkn : 0 ≤ 3 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by positivity
  calc (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) * (3 / (newtR2 w ^ 2 * Real.sqrt (newtR2 w)))
      = 3 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) * (1 / (newtR2 w ^ 2 * Real.sqrt (newtR2 w))) := by ring
    _ ≤ 3 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) *
          ((K_g ^ 2 * Real.sqrt K_g) * ((1 / (1 + |z.1|) ^ 2) * (1 / (1 + ‖z.2‖) ^ 3))) :=
        mul_le_mul_of_nonneg_left hinv hkn
    _ = 3 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) * (K_g ^ 2 * Real.sqrt K_g) *
          ((1 / (1 + |z.1|) ^ 2) * (1 / (1 + ‖z.2‖) ^ 3)) := by ring

private theorem smoothedNewtonian_area_not_integrable :
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 2 2 +
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 3 3) := by
  intro hint
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hint_prod : Integrable (fun p : ℝ × ℝ => 4 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)) volume := by
    refine (hmp.integrable_comp_emb e.measurableEmbedding).1 ?_
    refine hint.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_def, e, MeasurableEquiv.finTwoArrow_apply,
      smoothedNewtonianPerturbation, stdEdgeParam, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, ite_true, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, add_zero]
    ring
  have hstrip : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ (-1 : ℝ)) (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1) volume := by
    have hsub : IntegrableOn (fun p : ℝ × ℝ => 4 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2))
        (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1) volume := hint_prod.integrableOn
    refine hsub.mono' (Measurable.aestronglyMeasurable
      (by exact (measurable_fst.pow_const (-1 : ℝ)))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hp1 : 1 < p.1 := hp.1
    have hp2_pos : 0 < p.2 := hp.2.1
    have hp2_lt : p.2 < 1 := hp.2.2
    have hsq : 1 + p.1 ^ 2 + p.2 ^ 2 ≤ (2 * p.1) ^ 2 := by nlinarith
    have hsr : Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) ≤ 2 * p.1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * p.1)]
      exact Real.sqrt_le_sqrt hsq
    rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.2 (by linarith))]
    have hpos_sr : 0 < Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hpos_sr]
    linarith
  have h1d : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
    rw [IntegrableOn, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict] at hstrip
    have h2 := integrable_prod_iff hstrip.aestronglyMeasurable |>.1 hstrip
    have hconst : Integrable (fun x : ℝ => ∫ _y : ℝ in Ioo (0 : ℝ) 1, ‖x ^ (-1 : ℝ)‖)
        (volume.restrict (Ioi (1 : ℝ))) := h2.2
    have hvol : (volume (Ioo (0 : ℝ) 1)).toReal = 1 := by
      rw [Real.volume_Ioo]; norm_num
    have heq : (fun x : ℝ => ∫ _y : ℝ in Ioo (0 : ℝ) 1, ‖x ^ (-1 : ℝ)‖) =
        fun x => ‖x ^ (-1 : ℝ)‖ := by
      ext x
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, hvol, one_mul]
    rw [heq] at hconst
    exact (integrable_norm_iff (Measurable.aestronglyMeasurable
      (measurable_id.pow_const (-1 : ℝ)))).1 hconst
  have hiff := (integrableOn_Ioi_rpow_iff (s := -1) (t := 1) zero_lt_one).1 h1d
  linarith

private theorem smoothedNewtonian_areaAccel_neg :
    areaAccel smoothedNewtonianPerturbation 1 0 < 0 := by
  rw [areaAccel_eq_areaSecondDeriv_pullback smoothedNewtonian_smooth 1 0]
  have hpb : pullbackPerturbation 1 smoothedNewtonianPerturbation = smoothedNewtonianPerturbation := by
    ext x a b
    change ((sl2c_to_lorentz 1).valᵀ * smoothedNewtonianPerturbation ((sl2c_to_lorentz 1).val *ᵥ x + 0) *
      (sl2c_to_lorentz 1).val) a b = _
    simp [map_one, RestrictedLorentzGroup.one_val]
  rw [hpb]
  have hnd2 : ∀ y : Fin 2 → ℝ,
      nullDeriv (nullDeriv (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3)) (edgePoint 0 0 y) =
        -4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2)) := by
    intro y
    have hfun : (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3) = fun z => 2 * newtU z := by
      ext z
      simp only [smoothedNewtonianPerturbation, newtU, newtR2, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ite_true, mul_one]
      ring
    have hnd1 : nullDeriv (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3) = fun z => 2 * pd 1 newtU z := by
      ext z; rw [hfun]; unfold nullDeriv
      rw [pd_const_mul 2 (contDiff_newtU.differentiable (by simp) z) 0,
        pd_const_mul 2 (contDiff_newtU.differentiable (by simp) z) 1, pd_newtU 0 z, newtUGrad]
      simp
    change pd 0 (nullDeriv (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3)) (edgePoint 0 0 y) +
      pd 1 (nullDeriv (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3)) (edgePoint 0 0 y) = _
    rw [hnd1]
    have d1 := differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ contDiff_newtU.contDiffOn 1) (mem_univ (edgePoint 0 0 y))
    rw [pd_const_mul 2 d1 0, pd_const_mul 2 d1 1, pd_pd_newtU 0 1, pd_pd_newtU 1 1,
      newtUHess, newtUHess]
    simp only [edgePoint, newtR2, Pi.zero_apply, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
    ring
  unfold areaSecondDeriv
  have hpos_int : 0 < ∫ y : Fin 2 → ℝ,
      4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2)) := by
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))) := by
      have hq : Continuous (fun y : Fin 2 → ℝ => 1 + y 0 ^ 2 + y 1 ^ 2) :=
        (continuous_const.add ((continuous_apply 0).pow 2)).add ((continuous_apply 1).pow 2)
      exact continuous_const.div (hq.mul (Real.continuous_sqrt.comp hq))
        (fun y => mul_ne_zero
          (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)] : (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2).ne'
          (Real.sqrt_pos.2 (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])).ne')
    have hint : Integrable (fun y : Fin 2 → ℝ =>
        4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))) := by
      have hdom := integrable_rpow_neg_one_add_norm_sq (E := Fin 2 → ℝ) (μ := volume) (r := 3)
        (by simp; norm_num)
      refine (hdom.const_mul 4).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      have hnorm : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
      have h1 : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have h2 : 1 + ‖y‖ ^ 2 ≤ 1 + y 0 ^ 2 + y 1 ^ 2 := by linarith
      have hrpow : (1 + ‖y‖ ^ 2) ^ (-(3 : ℝ) / 2) =
          1 / ((1 + ‖y‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
        rw [show (-(3 : ℝ) / 2) = -(1 + (1 / 2 : ℝ)) by norm_num, Real.rpow_neg h1.le,
          Real.rpow_add h1, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), hrpow, mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul h2 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (by positivity))
    rw [integral_pos_iff_support_of_nonneg (fun y => by positivity) hint]
    have hsupp : Function.support (fun y : Fin 2 → ℝ =>
        4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))) = Set.univ := by
      ext y; simp only [Function.mem_support, mem_univ, iff_true]
      exact (div_pos (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity)))).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  have heq_neg : ∫ y : Fin 2 → ℝ,
      nullDeriv (nullDeriv (fun z => smoothedNewtonianPerturbation z 2 2 +
        smoothedNewtonianPerturbation z 3 3)) (edgePoint 0 0 y) =
      -(∫ y : Fin 2 → ℝ,
        4 / ((1 + y 0 ^ 2 + y 1 ^ 2) * Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hnd2 y]; ring
  rw [heq_neg]
  linarith

theorem smoothedNewtonian_admissible_witness :
    AdmissiblePerturbation smoothedNewtonianPerturbation ∧
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 2 2 +
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 3 3) ∧
    areaAccel smoothedNewtonianPerturbation 1 0 < 0 ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix smoothedNewtonianPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec =
    -areaAccel smoothedNewtonianPerturbation 1 0 := by
  have hadm : AdmissiblePerturbation smoothedNewtonianPerturbation :=
    ⟨smoothedNewtonian_smooth, smoothedNewtonian_symm,
      smoothedNewtonian_plane_decay, smoothedNewtonian_ricci_integrable⟩
  have heq_f2 := integral_linRicci_poincare_eq_neg_areaAccel hadm 1 0
  have hpoinc1 : ∀ y : Fin 2 → ℝ, poincareEdgeParam 1 0 y = stdEdgeParam 0 y := fun y => by
    change lorentzAction (sl2c_to_lorentz 1) (stdEdgeParam 0 y) + 0 = stdEdgeParam 0 y
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val]
  have hdir1 : poincareNullDir 1 = stdNullVec := by
    change lorentzAction (sl2c_to_lorentz 1) stdNullVec = stdNullVec
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val]
  simp_rw [hpoinc1, hdir1] at heq_f2
  exact ⟨hadm, smoothedNewtonian_area_not_integrable, smoothedNewtonian_areaAccel_neg, heq_f2⟩

private def gauss2D (y : Fin 2 → ℝ) : ℝ := Real.exp (-(y 0 ^ 2 + y 1 ^ 2))

private theorem integrable_gauss2D : Integrable gauss2D volume := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hprod : Integrable (fun p : ℝ × ℝ => Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)) volume :=
    (integrable_exp_neg_mul_sq zero_lt_one).mul_prod (integrable_exp_neg_mul_sq zero_lt_one)
  have hpull := (hmp.integrable_comp_emb e.measurableEmbedding).2 hprod
  refine hpull.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_def, e, MeasurableEquiv.finTwoArrow_apply, gauss2D]
  rw [← Real.exp_add]
  congr 1; ring

private theorem integral_gauss2D_pos : 0 < ∫ y : Fin 2 → ℝ, gauss2D y := by
  have hnn : ∀ y : Fin 2 → ℝ, 0 ≤ gauss2D y := fun y => (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hnn integrable_gauss2D]
  have hsupp : Function.support gauss2D = Set.univ := by
    ext y; simp [gauss2D, (Real.exp_pos _).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

theorem expandingGaussian_convergent_area_witness :
    Smooth Set.univ expandingGaussianPerturbation ∧
    (∀ x, (expandingGaussianPerturbation x)ᵀ = expandingGaussianPerturbation x) ∧
    0 < firstOrderArea expandingGaussianPerturbation 0 0 ∧
    0 < areaFirstDeriv expandingGaussianPerturbation 0 0 ∧
    Tendsto (areaFirstDeriv expandingGaussianPerturbation 0) atTop atTop ∧
    0 < areaSecondDeriv expandingGaussianPerturbation 0 0 ∧
    deriv (deriv (firstOrderArea expandingGaussianPerturbation 0)) 0 =
      areaSecondDeriv expandingGaussianPerturbation 0 0 ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix expandingGaussianPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec =
    -deriv (deriv (firstOrderArea expandingGaussianPerturbation 0)) 0 ∧
    HasDerivAt
      (fun ε => ∫ y : Fin 2 → ℝ,
        (inducedAreaDensity expandingGaussianPerturbation ε (stdEdgeParam 0 y) - 1))
      (firstOrderArea expandingGaussianPerturbation 0 0) 0 := by
  let p : (Fin 4 → ℝ) → ℝ := fun x => 1 + (x 0 + x 1) + (x 0 + x 1) ^ 2
  let g2 : (Fin 4 → ℝ) → ℝ := fun x => Real.exp (-(x 2 ^ 2 + x 3 ^ 2))
  let f22 : (Fin 4 → ℝ) → ℝ := fun x => p x * g2 x
  have hp_s : ContDiff ℝ ∞ p := by
    have p0 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 0) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have p1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 1) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    exact (contDiff_const.add (p0.add p1)).add ((p0.add p1).pow 2)
  have hg2_s : ContDiff ℝ ∞ g2 := by
    have p2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 2) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have p3 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 3) :=
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    exact Real.contDiff_exp.comp (((p2.pow 2).add (p3.pow 2)).neg)
  have hf22_s : ContDiff ℝ ∞ f22 := hp_s.mul hg2_s
  have hsmooth : Smooth Set.univ expandingGaussianPerturbation := by
    intro a b
    have heq : (fun x => expandingGaussianPerturbation x a b) =
        fun x => f22 x * (if a = 2 ∧ b = 2 then 1 else 0) := rfl
    rw [heq]
    exact (hf22_s.mul contDiff_const).contDiffOn
  have hsymm : ∀ x, (expandingGaussianPerturbation x)ᵀ = expandingGaussianPerturbation x := by
    intro x; ext a b
    fin_cases a <;> fin_cases b <;> simp [expandingGaussianPerturbation]
  have htrace_eq : (fun z => expandingGaussianPerturbation z 2 2 +
      expandingGaussianPerturbation z 3 3) = f22 := by
    ext z; simp [expandingGaussianPerturbation, f22, p, g2]
  have hnd1_f22 : ∀ x : Fin 4 → ℝ, nullDeriv f22 x = (2 + 4 * (x 0 + x 1)) * g2 x := by
    intro x
    have hpd0 : pd 0 f22 x = (1 + 2 * (x 0 + x 1)) * g2 x := by
      rw [pd_eq_deriv_line (hf22_s.differentiable (by simp) x) 0]
      have hfun : (fun t : ℝ => f22 (x + t • Pi.single 0 1)) =
          fun t => (1 + ((x 0 + t) + x 1) + ((x 0 + t) + x 1) ^ 2) * g2 x := by
        ext t; simp [f22, p, g2]
      rw [hfun]
      have hd1 : HasDerivAt (fun t : ℝ => (x 0 + t) + x 1) 1 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id 0)).add_const (x 1)
      have hd : HasDerivAt (fun t : ℝ => (1 + ((x 0 + t) + x 1) + ((x 0 + t) + x 1) ^ 2) * g2 x)
          ((1 + 2 * (x 0 + x 1)) * g2 x) 0 := by
        have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hd1).fun_add (hd1.pow 2)).mul_const (g2 x)
        convert h using 1; ring
      exact hd.deriv
    have hpd1 : pd 1 f22 x = (1 + 2 * (x 0 + x 1)) * g2 x := by
      rw [pd_eq_deriv_line (hf22_s.differentiable (by simp) x) 1]
      have hfun : (fun t : ℝ => f22 (x + t • Pi.single 1 1)) =
          fun t => (1 + (x 0 + (x 1 + t)) + (x 0 + (x 1 + t)) ^ 2) * g2 x := by
        ext t; simp [f22, p, g2]
      rw [hfun]
      have hd1 : HasDerivAt (fun t : ℝ => x 0 + (x 1 + t)) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x 0)).fun_add
          ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id 0))
      have hd : HasDerivAt (fun t : ℝ => (1 + (x 0 + (x 1 + t)) + (x 0 + (x 1 + t)) ^ 2) * g2 x)
          ((1 + 2 * (x 0 + x 1)) * g2 x) 0 := by
        have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hd1).fun_add (hd1.pow 2)).mul_const (g2 x)
        convert h using 1; ring
      exact hd.deriv
    unfold nullDeriv; rw [hpd0, hpd1]; ring
  have hnd2_f22 : ∀ x : Fin 4 → ℝ, nullDeriv (nullDeriv f22) x = 8 * g2 x := by
    intro x
    have h1 : nullDeriv f22 = fun z => (2 + 4 * (z 0 + z 1)) * g2 z := funext hnd1_f22
    have hpd0 : pd 0 (nullDeriv f22) x = 4 * g2 x := by
      rw [pd_eq_deriv_line ((smooth_nullDeriv hf22_s).differentiable (by simp) x) 0, h1]
      let e0 : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
      have hfun : (fun t : ℝ => (2 + 4 * ((x + t • e0) 0 + (x + t • e0) 1)) *
          g2 (x + t • e0)) = fun t => (2 + 4 * ((x 0 + t) + x 1)) * g2 x := by
        ext t; simp [g2, e0]
      change deriv (fun t : ℝ => (2 + 4 * ((x + t • e0) 0 + (x + t • e0) 1)) * g2 (x + t • e0)) 0 = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (2 + 4 * ((x 0 + t) + x 1)) * g2 x) (4 * g2 x) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add
          ((((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id' 0)).add_const (x 1)).const_mul 4)).mul_const (g2 x)
        rw [show (0 + 4 * (0 + 1)) * g2 x = 4 * g2 x by ring] at h
        exact h
      exact hd.deriv
    have hpd1 : pd 1 (nullDeriv f22) x = 4 * g2 x := by
      rw [pd_eq_deriv_line ((smooth_nullDeriv hf22_s).differentiable (by simp) x) 1, h1]
      let e1 : Fin 4 → ℝ := Pi.single 1 (1 : ℝ)
      have hfun : (fun t : ℝ => (2 + 4 * ((x + t • e1) 0 + (x + t • e1) 1)) *
          g2 (x + t • e1)) = fun t => (2 + 4 * (x 0 + (x 1 + t))) * g2 x := by
        ext t; simp [g2, e1]
      change deriv (fun t : ℝ => (2 + 4 * ((x + t • e1) 0 + (x + t • e1) 1)) * g2 (x + t • e1)) 0 = _
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => (2 + 4 * (x 0 + (x 1 + t))) * g2 x) (4 * g2 x) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_add
          (((hasDerivAt_const (0 : ℝ) (x 0)).fun_add
            ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id' 0))).const_mul 4)).mul_const (g2 x)
        rw [show (0 + 4 * (0 + (0 + 1))) * g2 x = 4 * g2 x by ring] at h
        exact h
      exact hd.deriv
    change pd 0 (nullDeriv f22) x + pd 1 (nullDeriv f22) x = 8 * g2 x
    rw [hpd0, hpd1]; ring
  let G : ℝ := ∫ y : Fin 2 → ℝ, gauss2D y
  have hGpos : 0 < G := integral_gauss2D_pos
  have hA0 : firstOrderArea expandingGaussianPerturbation 0 0 = (1 / 2) * G := by
    unfold firstOrderArea
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [congrFun htrace_eq (edgePoint 0 0 y)]
    simp [f22, p, g2, edgePoint, gauss2D]
  have hA1 : ∀ s : ℝ, areaFirstDeriv expandingGaussianPerturbation 0 s = (1 + 4 * s) * G := by
    intro s
    unfold areaFirstDeriv
    rw [htrace_eq]
    have heq : (fun y : Fin 2 → ℝ => nullDeriv f22 (edgePoint 0 s y)) =
        fun y => (2 + 8 * s) * gauss2D y := funext fun y => by
      rw [hnd1_f22]
      simp only [edgePoint, g2, gauss2D, Pi.zero_apply, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [heq, integral_const_mul]
    ring
  have hA2 : areaSecondDeriv expandingGaussianPerturbation 0 0 = 4 * G := by
    unfold areaSecondDeriv
    rw [htrace_eq]
    have heq : (fun y : Fin 2 → ℝ => nullDeriv (nullDeriv f22) (edgePoint 0 0 y)) =
        fun y => 8 * gauss2D y := funext fun y => by
      rw [hnd2_f22]
      simp [edgePoint, g2, gauss2D]
    rw [heq, integral_const_mul]
    ring
  have hhint0 : Integrable (fun y : Fin 2 → ℝ =>
      expandingGaussianPerturbation (edgePoint 0 0 y) 2 2 +
      expandingGaussianPerturbation (edgePoint 0 0 y) 3 3) := by
    have heq : (fun y : Fin 2 → ℝ => expandingGaussianPerturbation (edgePoint 0 0 y) 2 2 +
        expandingGaussianPerturbation (edgePoint 0 0 y) 3 3) = gauss2D := funext fun y => by
      simp [expandingGaussianPerturbation, edgePoint, gauss2D]
    rw [heq]; exact integrable_gauss2D
  have hdom1 : ∀ s ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => expandingGaussianPerturbation z 2 2 +
        expandingGaussianPerturbation z 3 3) (edgePoint 0 s y)| ≤ 10 * gauss2D y := by
    intro s hs y
    rw [htrace_eq, hnd1_f22]
    have hg : g2 (edgePoint 0 s y) = gauss2D y := by simp [g2, edgePoint, gauss2D]
    have h01 : edgePoint 0 s y 0 + edgePoint 0 s y 1 = 2 * s := by simp [edgePoint]; ring
    have hgp : 0 < gauss2D y := Real.exp_pos _
    rw [hg, h01, abs_mul, abs_of_pos hgp]
    have hsabs : |2 + 4 * (2 * s)| ≤ 10 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    exact mul_le_mul_of_nonneg_right hsabs hgp.le
  have hdom2 : ∀ s ∈ Ioo (0 - (1 : ℝ)) (0 + 1), ∀ y : Fin 2 → ℝ,
      |nullDeriv (nullDeriv (fun z => expandingGaussianPerturbation z 2 2 +
        expandingGaussianPerturbation z 3 3)) (edgePoint 0 s y)| ≤ 8 * gauss2D y := by
    intro s _ y
    rw [htrace_eq, hnd2_f22]
    have hg : g2 (edgePoint 0 s y) = gauss2D y := by simp [g2, edgePoint, gauss2D]
    have hgp : 0 < gauss2D y := Real.exp_pos _
    rw [hg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hgp]
  have hV_zero : ∀ (i : Fin 4) (x : Fin 4 → ℝ), transverseDivField expandingGaussianPerturbation i x = 0 := by
    intro i x
    have h1 : (fun z => expandingGaussianPerturbation z i 0 + expandingGaussianPerturbation z i 1) =
        fun _ => 0 := funext fun z => by
      fin_cases i <;> simp [expandingGaussianPerturbation]
    have h2 : (fun z => quad (expandingGaussianPerturbation z) stdNullVec stdNullVec) =
        fun _ => 0 := funext fun z => by
      rw [quad_stdNullVec]; simp [expandingGaussianPerturbation]
    unfold transverseDivField nullDeriv
    rw [h1, h2, pd_const, pd_const, pd_const]; ring
  have hric_pt : ∀ y : Fin 2 → ℝ,
      quad (linRicciMatrix expandingGaussianPerturbation (edgePoint 0 0 y)) stdNullVec stdNullVec =
        -(4 * gauss2D y) := by
    intro y
    rw [linRicci_null_eq_transverse_div_sub_area hsmooth hsymm (edgePoint 0 0 y),
      show transverseDivField expandingGaussianPerturbation 2 = fun _ => 0 from funext (hV_zero 2),
      show transverseDivField expandingGaussianPerturbation 3 = fun _ => 0 from funext (hV_zero 3),
      pd_const, pd_const, htrace_eq, hnd2_f22]
    have hg : g2 (edgePoint 0 0 y) = gauss2D y := by simp [g2, edgePoint, gauss2D]
    rw [hg]; ring
  have hintRic : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix expandingGaussianPerturbation (edgePoint 0 0 y)) stdNullVec stdNullVec) := by
    rw [show (fun y : Fin 2 → ℝ => quad (linRicciMatrix expandingGaussianPerturbation (edgePoint 0 0 y))
        stdNullVec stdNullVec) = fun y => -(4 * gauss2D y) from funext hric_pt]
    exact (integrable_gauss2D.const_mul 4).neg
  have hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField expandingGaussianPerturbation 2 (edgePoint 0 0 y)| +
        |transverseDivField expandingGaussianPerturbation 3 (edgePoint 0 0 y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0) := by
    simp only [hV_zero, abs_zero, add_zero, mul_zero]
    exact tendsto_const_nhds
  have hdd := (hasDerivAt_second_firstOrderArea hsmooth 0 zero_lt_one hhint0
    (integrable_gauss2D.const_mul 10) (integrable_gauss2D.const_mul 8) hdom1 hdom2).2
  have hf2 := integral_linRicci_null_eq_neg_second_deriv_firstOrderArea hsmooth hsymm 0 zero_lt_one
    hhint0 (integrable_gauss2D.const_mul 10) (integrable_gauss2D.const_mul 8) hdom1 hdom2
    hintRic hdecay
  have hexcess := hasDerivAt_excessPlaneArea (h := expandingGaussianPerturbation) (x₀ := 0) (s := 0)
    ⟨1, fun y i j => by
      fin_cases i <;> fin_cases j
      · have hle : gauss2D y ≤ 1 := by
          unfold gauss2D
          exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
        simpa [expandingGaussianPerturbation, edgePoint, gauss2D, abs_of_pos (Real.exp_pos _)] using hle
      · simp [expandingGaussianPerturbation]
      · simp [expandingGaussianPerturbation]
      · simp [expandingGaussianPerturbation]⟩
    (fun i j => by
      fin_cases i <;> fin_cases j
      · refine integrable_gauss2D.congr (Eventually.of_forall fun y => ?_)
        change gauss2D y = expandingGaussianPerturbation (edgePoint 0 0 y) 2 2
        simp only [expandingGaussianPerturbation, edgePoint, gauss2D, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, Pi.zero_apply, zero_add,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      · simp [expandingGaussianPerturbation]
      · simp [expandingGaussianPerturbation]
      · simp [expandingGaussianPerturbation])
  have htend : Tendsto (areaFirstDeriv expandingGaussianPerturbation 0) atTop atTop := by
    rw [show areaFirstDeriv expandingGaussianPerturbation 0 = fun s => (1 + 4 * s) * G from funext hA1]
    exact (tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).atTop_mul_const hGpos
  refine ⟨hsmooth, hsymm, by rw [hA0]; linarith, by rw [hA1 0]; linarith, htend,
    by rw [hA2]; linarith, hdd, ?_, ?_⟩
  · simpa only [edgePoint_zero] using hf2
  · simpa only [edgePoint_zero] using hexcess

theorem compactGauge_nonzero_witness :
    ∃ ξ : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      pureGauge ξ 0 2 2 ≠ 0 ∧
      firstOrderArea (pureGauge ξ) 0 0 = 0 ∧
      areaSecondDeriv (pureGauge ξ) 0 0 = 0 := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) := ⟨1, 2, by norm_num, by norm_num⟩
  let ξ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => Pi.single 2 (x 2 * b (e x))
  have hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a) := fun a => by
    by_cases ha : a = 2
    · subst ha
      have heq : (fun x => ξ x 2) = fun x => x 2 * b (e x) := by
        ext x; simp [ξ]
      rw [heq]
      exact (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.mul
        (b.contDiff.comp e.contDiff)
    · have heq : (fun x => ξ x a) = fun _ => 0 := by
        ext x; simp [ξ, Pi.single_eq_of_ne ha]
      rw [heq]
      exact contDiff_const
  have hsupp : HasCompactSupport ξ := by
    have hb : HasCompactSupport (fun x : Fin 4 → ℝ => b (e x)) :=
      b.hasCompactSupport.comp_homeomorph e.toHomeomorph
    refine hb.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => subset_tsupport _ ?_) isClosed_closure)
    intro h0
    apply hx
    simp [ξ, h0]
  have hne : pureGauge ξ 0 2 2 ≠ 0 := by
    have hev : (fun z : Fin 4 → ℝ => ξ z 2) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun z => z 2 := by
      have hb1 : (fun z : Fin 4 → ℝ => b (e z)) =ᶠ[𝓝 (0 : Fin 4 → ℝ)] fun _ => 1 := by
        have ht : Tendsto e (𝓝 (0 : Fin 4 → ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin 4))) := by
          have h := (e.continuous.continuousAt (x := (0 : Fin 4 → ℝ))).tendsto
          rwa [map_zero] at h
        exact ht.eventually b.eventuallyEq_one
      filter_upwards [hb1] with z hz
      simp [ξ, hz]
    have hpd : pd 2 (fun z => ξ z 2) 0 = 1 := by
      rw [pd, hev.fderiv_eq]
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := 0)
      change (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) 0) (Pi.single 2 1) = 1
      rw [hproj.fderiv]
      simp
    simp only [pureGauge, Matrix.of_apply, hpd]
    norm_num
  exact ⟨ξ, hξ, hsupp, hne,
    firstOrderArea_pureGauge_eq_zero hξ hsupp 0 0,
    areaSecondDeriv_pureGauge_eq_zero hξ hsupp 0 0⟩

theorem invLinearDecay_fails_area_identity :
    Smooth Set.univ invLinearDecayPerturbation ∧
    (∀ x, (invLinearDecayPerturbation x)ᵀ = invLinearDecayPerturbation x) ∧
    (∀ y : Fin 2 → ℝ, invLinearDecayPerturbation (stdEdgeParam 0 y) = 0) ∧
    (∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => invLinearDecayPerturbation z a b) (stdEdgeParam 0 y)| ≤ 2 / (1 + ‖y‖)) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec) ∧
    areaSecondDeriv invLinearDecayPerturbation 0 0 = 0 ∧
    0 < ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec ≠
    -areaSecondDeriv invLinearDecayPerturbation 0 0 := by
  let g2 : (Fin 4 → ℝ) → ℝ := fun x => x 2 / (1 + x 2 ^ 2 + x 3 ^ 2)
  let g3 : (Fin 4 → ℝ) → ℝ := fun x => x 3 / (1 + x 2 ^ 2 + x 3 ^ 2)
  have hden_s : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => 1 + x 2 ^ 2 + x 3 ^ 2) := by
    have p2 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 2) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have p3 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 3) :=
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    exact (contDiff_const.add (p2.pow 2)).add (p3.pow 2)
  have hg2_s : ContDiff ℝ ∞ g2 :=
    (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.div hden_s
      (fun x => by positivity)
  have hg3_s : ContDiff ℝ ∞ g3 :=
    (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.div hden_s
      (fun x => by positivity)
  have hp0_s : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 0) :=
    (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have heq2 : (fun z : Fin 4 → ℝ => z 0 * z 2 / (1 + z 2 ^ 2 + z 3 ^ 2)) = fun z => z 0 * g2 z :=
    funext fun z => by simp [g2, mul_div_assoc]
  have heq3 : (fun z : Fin 4 → ℝ => z 0 * z 3 / (1 + z 2 ^ 2 + z 3 ^ 2)) = fun z => z 0 * g3 z :=
    funext fun z => by simp [g3, mul_div_assoc]
  have hsmooth : Smooth Set.univ invLinearDecayPerturbation := by
    intro a b
    unfold invLinearDecayPerturbation
    dsimp only [Matrix.of_apply]
    by_cases h2 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
    · simp only [h2, ↓reduceIte]; rw [heq2]; exact (hp0_s.mul hg2_s).contDiffOn
    · by_cases h3 : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
      · simp only [h2, h3, ↓reduceIte]; rw [heq3]; exact (hp0_s.mul hg3_s).contDiffOn
      · simp only [h2, h3, ↓reduceIte]; exact contDiffOn_const
  have hsymm : ∀ x, (invLinearDecayPerturbation x)ᵀ = invLinearDecayPerturbation x := by
    intro x; ext a b
    fin_cases a <;> fin_cases b <;> simp [invLinearDecayPerturbation]
  have hzero_P0 : ∀ y : Fin 2 → ℝ, invLinearDecayPerturbation (stdEdgeParam 0 y) = 0 := by
    intro y; ext a b
    fin_cases a <;> fin_cases b <;> simp [invLinearDecayPerturbation, stdEdgeParam]
  have hpd_mul_x0 : ∀ {g : (Fin 4 → ℝ) → ℝ}, ContDiff ℝ ∞ g → ∀ (c : Fin 4) (x : Fin 4 → ℝ),
      x 0 = 0 → pd c (fun z => z 0 * g z) x = if c = 0 then g x else 0 := by
    intro g hg c x hx0
    rw [pd_mul (hp0_s.differentiable (by simp) x) (hg.differentiable (by simp) x), hx0, zero_mul,
      add_zero]
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)
    change (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) x) (Pi.single c 1) * g x = _
    rw [hproj.fderiv]
    fin_cases c <;> simp
  have hbd_frac : ∀ (y : Fin 2 → ℝ) (i : Fin 2), |y i| / (1 + y 0 ^ 2 + y 1 ^ 2) ≤ 2 / (1 + ‖y‖) := by
    intro y i
    have h1 : 0 < 1 + y 0 ^ 2 + y 1 ^ 2 := by positivity
    have h2 : 0 < 1 + ‖y‖ := by positivity
    rw [div_le_div_iff₀ h1 h2]
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
    have hnorm_sq : ‖y‖ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := norm_fin2_sq_le y
    nlinarith [norm_nonneg y, sq_nonneg (1 - ‖y‖)]
  have hderiv_bd : ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => invLinearDecayPerturbation z a b) (stdEdgeParam 0 y)| ≤ 2 / (1 + ‖y‖) := by
    intro y a b c
    have hx0 : stdEdgeParam 0 y 0 = 0 := rfl
    have hden_pos : 0 < 1 + y 0 ^ 2 + y 1 ^ 2 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    unfold invLinearDecayPerturbation
    dsimp only [Matrix.of_apply]
    by_cases h2 : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
    · simp only [h2, ↓reduceIte]
      rw [heq2, hpd_mul_x0 hg2_s c _ hx0]
      split_ifs
      · simpa [g2, stdEdgeParam, abs_div, abs_of_pos hden_pos] using hbd_frac y 0
      · rw [abs_zero]; positivity
    · by_cases h3 : (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)
      · simp only [h2, h3, ↓reduceIte]
        rw [heq3, hpd_mul_x0 hg3_s c _ hx0]
        split_ifs
        · simpa [g3, stdEdgeParam, abs_div, abs_of_pos hden_pos] using hbd_frac y 1
        · rw [abs_zero]; positivity
      · simp only [h2, h3, ↓reduceIte, pd_const, abs_zero]; positivity
  have hV2 : transverseDivField invLinearDecayPerturbation 2 = g2 := by
    ext x
    have h1 : (fun z => invLinearDecayPerturbation z 2 0 + invLinearDecayPerturbation z 2 1) =
        fun z => z 0 * g2 z := funext fun z => by
      simp [invLinearDecayPerturbation, g2, mul_div_assoc]
    have hq : (fun z => quad (invLinearDecayPerturbation z) stdNullVec stdNullVec) = fun _ => 0 :=
      funext fun z => by rw [quad_stdNullVec]; simp [invLinearDecayPerturbation]
    unfold transverseDivField nullDeriv
    rw [h1, hq, pd_const, mul_zero, sub_zero]
    have hp0 : pd 0 (fun z => z 0 * g2 z) x = g2 x := by
      rw [pd_eq_deriv_line ((hp0_s.mul hg2_s).differentiable (by simp) x) 0]
      let e0 : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
      have hfun : (fun t : ℝ => (x + t • e0) 0 * g2 (x + t • e0)) = fun t => (x 0 + t) * g2 x := by
        ext t; simp [g2, e0]
      change deriv (fun t : ℝ => (x + t • e0) 0 * g2 (x + t • e0)) 0 = _
      rw [hfun]
      simp
    have hp1 : pd 1 (fun z => z 0 * g2 z) x = 0 := by
      rw [pd_eq_deriv_line ((hp0_s.mul hg2_s).differentiable (by simp) x) 1]
      let e1 : Fin 4 → ℝ := Pi.single 1 (1 : ℝ)
      have hfun : (fun t : ℝ => (x + t • e1) 0 * g2 (x + t • e1)) = fun _ => x 0 * g2 x := by
        ext t; simp [g2, e1]
      change deriv (fun t : ℝ => (x + t • e1) 0 * g2 (x + t • e1)) 0 = _
      rw [hfun]
      exact (hasDerivAt_const (0 : ℝ) (x 0 * g2 x)).deriv
    rw [hp0, hp1, add_zero]
  have hV3 : transverseDivField invLinearDecayPerturbation 3 = g3 := by
    ext x
    have h1 : (fun z => invLinearDecayPerturbation z 3 0 + invLinearDecayPerturbation z 3 1) =
        fun z => z 0 * g3 z := funext fun z => by
      simp [invLinearDecayPerturbation, g3, mul_div_assoc]
    have hq : (fun z => quad (invLinearDecayPerturbation z) stdNullVec stdNullVec) = fun _ => 0 :=
      funext fun z => by rw [quad_stdNullVec]; simp [invLinearDecayPerturbation]
    unfold transverseDivField nullDeriv
    rw [h1, hq, pd_const, mul_zero, sub_zero]
    have hp0 : pd 0 (fun z => z 0 * g3 z) x = g3 x := by
      rw [pd_eq_deriv_line ((hp0_s.mul hg3_s).differentiable (by simp) x) 0]
      let e0 : Fin 4 → ℝ := Pi.single 0 (1 : ℝ)
      have hfun : (fun t : ℝ => (x + t • e0) 0 * g3 (x + t • e0)) = fun t => (x 0 + t) * g3 x := by
        ext t; simp [g3, e0]
      change deriv (fun t : ℝ => (x + t • e0) 0 * g3 (x + t • e0)) 0 = _
      rw [hfun]
      simp
    have hp1 : pd 1 (fun z => z 0 * g3 z) x = 0 := by
      rw [pd_eq_deriv_line ((hp0_s.mul hg3_s).differentiable (by simp) x) 1]
      let e1 : Fin 4 → ℝ := Pi.single 1 (1 : ℝ)
      have hfun : (fun t : ℝ => (x + t • e1) 0 * g3 (x + t • e1)) = fun _ => x 0 * g3 x := by
        ext t; simp [g3, e1]
      change deriv (fun t : ℝ => (x + t • e1) 0 * g3 (x + t • e1)) 0 = _
      rw [hfun]
      exact (hasDerivAt_const (0 : ℝ) (x 0 * g3 x)).deriv
    rw [hp0, hp1, add_zero]
  have hric_val : ∀ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y)) stdNullVec stdNullVec =
        2 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
    intro y
    rw [linRicci_null_eq_transverse_div_sub_area hsmooth hsymm (stdEdgeParam 0 y), hV2, hV3]
    have htr0 : (fun z => invLinearDecayPerturbation z 2 2 + invLinearDecayPerturbation z 3 3) =
        fun _ => 0 := funext fun z => by simp [invLinearDecayPerturbation]
    have hnd0 : nullDeriv (nullDeriv (fun z => invLinearDecayPerturbation z 2 2 +
        invLinearDecayPerturbation z 3 3)) (stdEdgeParam 0 y) = 0 := by
      rw [htr0]
      have : nullDeriv (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 :=
        funext fun _ => by simp [nullDeriv, pd_const]
      rw [this]; simp [nullDeriv, pd_const]
    rw [hnd0, mul_zero, sub_zero]
    have hpd2 : pd 2 g2 (stdEdgeParam 0 y) =
        (1 + y 1 ^ 2 - y 0 ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      rw [pd_eq_deriv_line (hg2_s.differentiable (by simp) _) 2]
      let e2 : Fin 4 → ℝ := Pi.single 2 (1 : ℝ)
      have hfun : (fun t : ℝ => g2 (stdEdgeParam 0 y + t • e2)) =
          fun t => (y 0 + t) / (1 + (y 0 + t) ^ 2 + y 1 ^ 2) := by
        ext t
        have h2 : (stdEdgeParam 0 y + t • e2) 2 = y 0 + t := by simp [stdEdgeParam, e2]
        have h3 : (stdEdgeParam 0 y + t • e2) 3 = y 1 := by simp [stdEdgeParam, e2]
        simp only [g2, h2, h3]
      change deriv (fun t : ℝ => g2 (stdEdgeParam 0 y + t • e2)) 0 = _
      rw [hfun]
      have hnum : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (y 0)).fun_add (hasDerivAt_id 0)
      have hden : HasDerivAt (fun t : ℝ => 1 + (y 0 + t) ^ 2 + y 1 ^ 2) (2 * y 0) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hnum.fun_pow 2)).add_const (y 1 ^ 2)
        rw [show (0 : ℝ) + ((2 : ℕ) : ℝ) * (y 0 + 0) ^ (2 - 1) * 1 = 2 * y 0 by push_cast; ring] at h
        exact h
      have hdiv := hnum.fun_div hden (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
      rw [hdiv.deriv]; simp only [add_zero]; ring
    have hpd3 : pd 3 g3 (stdEdgeParam 0 y) =
        (1 + y 0 ^ 2 - y 1 ^ 2) / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
      rw [pd_eq_deriv_line (hg3_s.differentiable (by simp) _) 3]
      let e3 : Fin 4 → ℝ := Pi.single 3 (1 : ℝ)
      have hfun : (fun t : ℝ => g3 (stdEdgeParam 0 y + t • e3)) =
          fun t => (y 1 + t) / (1 + y 0 ^ 2 + (y 1 + t) ^ 2) := by
        ext t
        have h2 : (stdEdgeParam 0 y + t • e3) 2 = y 0 := by simp [stdEdgeParam, e3]
        have h3 : (stdEdgeParam 0 y + t • e3) 3 = y 1 + t := by simp [stdEdgeParam, e3]
        simp only [g3, h2, h3]
      change deriv (fun t : ℝ => g3 (stdEdgeParam 0 y + t • e3)) 0 = _
      rw [hfun]
      have hnum : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (y 1)).fun_add (hasDerivAt_id 0)
      have hden : HasDerivAt (fun t : ℝ => 1 + y 0 ^ 2 + (y 1 + t) ^ 2) (2 * y 1) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 + y 0 ^ 2)).fun_add (hnum.fun_pow 2)
        rw [show (0 : ℝ) + ((2 : ℕ) : ℝ) * (y 1 + 0) ^ (2 - 1) * 1 = 2 * y 1 by push_cast; ring] at h
        exact h
      have hdiv := hnum.fun_div hden (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
      rw [hdiv.deriv]; simp only [add_zero]; ring
    rw [hpd2, hpd3]; ring
  have hint_ric : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y)) stdNullVec stdNullVec) := by
    rw [show (fun y : Fin 2 → ℝ => quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec) = fun y => 2 * (1 / (1 + y 0 ^ 2 + y 1 ^ 2) ^ 2) from
      funext fun y => by rw [hric_val y]; ring]
    exact integrable_inv_one_add_sq_sq.const_mul 2
  have harea0 : areaSecondDeriv invLinearDecayPerturbation 0 0 = 0 := by
    unfold areaSecondDeriv
    have htr0 : (fun z => invLinearDecayPerturbation z 2 2 + invLinearDecayPerturbation z 3 3) =
        fun _ => 0 := funext fun z => by simp [invLinearDecayPerturbation]
    rw [htr0]
    have hnd1 : nullDeriv (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 :=
      funext fun _ => by simp [nullDeriv, pd_const]
    rw [hnd1, hnd1, integral_zero, mul_zero]
  have hpos : 0 < ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y)) stdNullVec stdNullVec := by
    rw [integral_pos_iff_support_of_nonneg (fun y => by rw [hric_val y]; positivity) hint_ric]
    have hsupp : Function.support (fun y : Fin 2 → ℝ =>
        quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y)) stdNullVec stdNullVec) =
        Set.univ := by
      ext y; simp only [Function.mem_support, mem_univ, iff_true, hric_val y]
      exact (div_pos (by norm_num) (by positivity)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  exact ⟨hsmooth, hsymm, hzero_P0, hderiv_bd, hint_ric, harea0, hpos, by rw [harea0, neg_zero]; exact hpos.ne'⟩

end WitnessesAndControls

assert_no_sorry inducedPlaneMetric_det
assert_no_sorry hasDerivAt_inducedAreaDensity
assert_no_sorry inducedAreaDensity_isLittleO
assert_no_sorry poincareInducedPlaneMetric_eq_pullback
assert_no_sorry hasDerivAt_compactRegionArea
assert_no_sorry hasDerivAt_excessPlaneArea
assert_no_sorry excessPlaneArea_isLittleO
assert_no_sorry linRicci_null_eq_transverse_div_sub_area
assert_no_sorry integral_plane_div_eq_zero_of_littleO
assert_no_sorry integral_linRicci_null_eq_neg_areaSecondDeriv
assert_no_sorry integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay
assert_no_sorry integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay
assert_no_sorry linRicciMatrix_pullbackPerturbation
assert_no_sorry areaAccel_eq_areaSecondDeriv_pullback
assert_no_sorry integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay
assert_no_sorry integral_linRicci_poincare_eq_neg_areaAccel
assert_no_sorry hasDerivAt_firstOrderArea
assert_no_sorry hasDerivAt_second_firstOrderArea
assert_no_sorry integral_linRicci_null_eq_neg_second_deriv_firstOrderArea
assert_no_sorry firstOrderArea_pureGauge_eq_zero
assert_no_sorry firstOrderArea_gaugeTransform
assert_no_sorry areaSecondDeriv_pureGauge_eq_zero
assert_no_sorry areaSecondDeriv_gaugeTransform
assert_no_sorry linRicci_pureGauge_eq_zero
assert_no_sorry smoothedNewtonian_admissible_witness
assert_no_sorry expandingGaussian_convergent_area_witness
assert_no_sorry compactGauge_nonzero_witness
assert_no_sorry invLinearDecay_fails_area_identity

assert_pure_kernel inducedPlaneMetric_det
assert_pure_kernel hasDerivAt_inducedAreaDensity
assert_pure_kernel inducedAreaDensity_isLittleO
assert_pure_kernel poincareInducedPlaneMetric_eq_pullback
assert_pure_kernel hasDerivAt_compactRegionArea
assert_pure_kernel hasDerivAt_excessPlaneArea
assert_pure_kernel excessPlaneArea_isLittleO
assert_pure_kernel linRicci_null_eq_transverse_div_sub_area
assert_pure_kernel integral_plane_div_eq_zero_of_littleO
assert_pure_kernel integral_linRicci_null_eq_neg_areaSecondDeriv
assert_pure_kernel integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay
assert_pure_kernel integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay
assert_pure_kernel linRicciMatrix_pullbackPerturbation
assert_pure_kernel areaAccel_eq_areaSecondDeriv_pullback
assert_pure_kernel integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay
assert_pure_kernel integral_linRicci_poincare_eq_neg_areaAccel
assert_pure_kernel hasDerivAt_firstOrderArea
assert_pure_kernel hasDerivAt_second_firstOrderArea
assert_pure_kernel integral_linRicci_null_eq_neg_second_deriv_firstOrderArea
assert_pure_kernel firstOrderArea_pureGauge_eq_zero
assert_pure_kernel firstOrderArea_gaugeTransform
assert_pure_kernel areaSecondDeriv_pureGauge_eq_zero
assert_pure_kernel areaSecondDeriv_gaugeTransform
assert_pure_kernel linRicci_pureGauge_eq_zero
assert_pure_kernel smoothedNewtonian_admissible_witness
assert_pure_kernel expandingGaussian_convergent_area_witness
assert_pure_kernel compactGauge_nonzero_witness
assert_pure_kernel invLinearDecay_fails_area_identity

assert_statement_coupled inducedPlaneMetric_det [inducedPlaneMetric]
assert_statement_coupled hasDerivAt_inducedAreaDensity [inducedAreaDensity]
assert_statement_coupled inducedAreaDensity_isLittleO [inducedAreaDensity]
assert_statement_coupled poincareInducedPlaneMetric_eq_pullback [poincareInducedPlaneMetric, pullbackPerturbation, inducedPlaneMetric, PoincareCover]
assert_statement_coupled hasDerivAt_compactRegionArea [inducedAreaDensity, edgePoint]
assert_statement_coupled hasDerivAt_excessPlaneArea [inducedAreaDensity, firstOrderArea, edgePoint]
assert_statement_coupled excessPlaneArea_isLittleO [inducedAreaDensity, firstOrderArea, edgePoint]
assert_statement_coupled linRicci_null_eq_transverse_div_sub_area [linRicciMatrix, quad, transverseDivField, nullDeriv, Smooth, pd]
assert_statement_coupled integral_plane_div_eq_zero_of_littleO [pd]
assert_statement_coupled integral_linRicci_null_eq_neg_areaSecondDeriv [linRicciMatrix, areaSecondDeriv, quad, transverseDivField, nullDeriv, Smooth]
assert_statement_coupled integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay [linRicciMatrix, areaSecondDeriv, quad, nullDeriv, Smooth, pd]
assert_statement_coupled integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay [linRicciMatrix, areaSecondDeriv, quad, nullDeriv, Smooth, pd]
assert_statement_coupled linRicciMatrix_pullbackPerturbation [linRicciMatrix, pullbackPerturbation, PoincareCover, sl2c_to_lorentz, Smooth]
assert_statement_coupled areaAccel_eq_areaSecondDeriv_pullback [areaAccel, areaSecondDeriv, pullbackPerturbation, PoincareCover, Smooth]
assert_statement_coupled integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay [linRicciMatrix, areaAccel, poincareEdgeParam, poincareNullDir, PoincareCover, quad, Smooth, pd]
assert_statement_coupled integral_linRicci_poincare_eq_neg_areaAccel [AdmissiblePerturbation, linRicciMatrix, areaAccel, poincareEdgeParam, poincareNullDir, PoincareCover, quad]
assert_statement_coupled hasDerivAt_firstOrderArea [firstOrderArea, areaFirstDeriv, nullDeriv, edgePoint, Smooth]
assert_statement_coupled hasDerivAt_second_firstOrderArea [firstOrderArea, areaSecondDeriv, nullDeriv, edgePoint, Smooth]
assert_statement_coupled integral_linRicci_null_eq_neg_second_deriv_firstOrderArea [linRicciMatrix, firstOrderArea, quad, transverseDivField, nullDeriv, Smooth]
assert_statement_coupled firstOrderArea_pureGauge_eq_zero [firstOrderArea, pureGauge]
assert_statement_coupled firstOrderArea_gaugeTransform [firstOrderArea, gaugeTransform]
assert_statement_coupled areaSecondDeriv_pureGauge_eq_zero [areaSecondDeriv, pureGauge]
assert_statement_coupled areaSecondDeriv_gaugeTransform [areaSecondDeriv, gaugeTransform, nullDeriv, Smooth]
assert_statement_coupled linRicci_pureGauge_eq_zero [linRicci, pureGauge]
assert_statement_coupled smoothedNewtonian_admissible_witness [AdmissiblePerturbation, smoothedNewtonianPerturbation, areaAccel, linRicciMatrix, quad]
assert_statement_coupled expandingGaussian_convergent_area_witness [expandingGaussianPerturbation, firstOrderArea, areaFirstDeriv, areaSecondDeriv, inducedAreaDensity, linRicciMatrix, Smooth]
assert_statement_coupled compactGauge_nonzero_witness [pureGauge, firstOrderArea, areaSecondDeriv]
assert_statement_coupled invLinearDecay_fails_area_identity [invLinearDecayPerturbation, linRicciMatrix, areaSecondDeriv, quad, Smooth, pd]

end PhysProof.LinearizedAreaIdentity
