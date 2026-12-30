import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.QFT.FreeField.PauliJordanLocalEnergy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-! Null-Ray Wedge Energy Derivatives — Flat-4D S'(s) <= 0 under DEC and S''(s) = 2pi int T(k,k) for symmetric conserved tensors and Klein-Gordon waves with locally uniform slice decay; classical energy integral only, not Araki entropy. -/

noncomputable section

open Filter MeasureTheory Matrix Set Topology
open PhysProof.CoordinateCurvature
open PhysProof.CurvedFieldConservation
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open scoped BigOperators ContDiff

namespace PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative

section GeometryAndTensors

def stdNullVec : MinkowskiSpace := ![1, 1, 0, 0]

def stdTimeVec : MinkowskiSpace := ![1, 0, 0, 0]

def slicePoint (t : ℝ) (x : Fin 3 → ℝ) : MinkowskiSpace := Fin.cons t x

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace := ![s, s, y 0, y 1]

def poincarePoint (g : PoincareGroup) (x : MinkowskiSpace) : MinkowskiSpace :=
  lorentzAction g.2 x + g.1

def poincareGroupEdgeParam (g : PoincareGroup) (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace :=
  poincarePoint g (stdEdgeParam s y)

def poincareGroupNullDir (g : PoincareGroup) : MinkowskiSpace :=
  lorentzAction g.2 stdNullVec

def poincareCoverToGroup (g : PoincareCover) : PoincareGroup :=
  (g.1, sl2c_to_lorentz g.2)

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : MinkowskiSpace :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def FlatConserved (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ (x : MinkowskiSpace) (ν : Fin 4),
    ∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => T y μ ν) x = 0

def IsFutureCausal (u : MinkowskiSpace) : Prop :=
  0 ≤ u 0 ∧ quad minkowskiMat u u ≤ 0

def SatisfiesDominantEnergyCondition
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ (x u v : MinkowskiSpace), IsFutureCausal u → IsFutureCausal v → 0 ≤ quad (T x) u v

def pullbackTensor (g : PoincareGroup)
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (z : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  g.2.val.transpose * T (poincarePoint g z) * g.2.val

def pullbackScalar (g : PoincareGroup) (φ : MinkowskiSpace → ℝ)
    (z : MinkowskiSpace) : ℝ :=
  φ (poincarePoint g z)

def canonicalScalarPotential (M : ℝ) (u : ℝ) : ℝ :=
  M ^ 2 * u ^ 2 / 2

def canonicalScalarStressEnergy (M : ℝ) (φ : MinkowskiSpace → ℝ) :
    MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => minkowskiMat) φ (canonicalScalarPotential M)

def IsKleinGordonSolution (M : ℝ) (φ : MinkowskiSpace → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∀ x : MinkowskiSpace, flatDalembertian φ x = M ^ 2 * φ x

def wedgeHalfSpace (s : ℝ) : Set (Fin 3 → ℝ) :=
  {x | s < x 0}

def nullRayWedgeEnergy (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ x in wedgeHalfSpace s, (x 0 - s) * T (slicePoint s x) 0 0

def nullRayWedgeEnergyFlux (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  -2 * Real.pi * ∫ x in wedgeHalfSpace s,
    quad (T (slicePoint s x)) stdTimeVec stdNullVec

def nullRayPlaneEnergyIntegral (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ y : Fin 2 → ℝ,
    quad (T (stdEdgeParam s y)) stdNullVec stdNullVec

def poincareWedgeEnergy (g : PoincareGroup)
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ x in wedgeHalfSpace s,
    (x 0 - s) *
      quad (T (poincarePoint g (slicePoint s x)))
        (lorentzAction g.2 stdTimeVec) (lorentzAction g.2 stdTimeVec)

def poincareWedgeEnergyFlux (g : PoincareGroup)
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  -2 * Real.pi * ∫ x in wedgeHalfSpace s,
    quad (T (poincarePoint g (slicePoint s x)))
      (lorentzAction g.2 stdTimeVec) (poincareGroupNullDir g)

def poincarePlaneEnergyIntegral (g : PoincareGroup)
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ y : Fin 2 → ℝ,
    quad (T (poincareGroupEdgeParam g s y)) (poincareGroupNullDir g) (poincareGroupNullDir g)

def HasLocallyUniformTensorSliceDecay
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ a b : Fin 4, ContDiff ℝ 1 (fun x => T x a b)) ∧
  ∀ (R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ℝ), |t| ≤ R → ∀ (x : Fin 3 → ℝ) (a b c : Fin 4),
      (1 + ‖x‖) ^ 5 * |T (slicePoint t x) a b| ≤ C ∧
      (1 + ‖x‖) ^ 5 * |pd c (fun y => T y a b) (slicePoint t x)| ≤ C

def HasLocallyUniformSliceDecay (φ : MinkowskiSpace → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧
  ∀ (R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ℝ), |t| ≤ R → ∀ (x : Fin 3 → ℝ),
      (1 + ‖x‖) ^ 3 * |φ (slicePoint t x)| ≤ C ∧
      (∀ a : Fin 4, (1 + ‖x‖) ^ 3 * |pd a φ (slicePoint t x)| ≤ C) ∧
      (∀ a b : Fin 4, (1 + ‖x‖) ^ 3 * |pd a (pd b φ) (slicePoint t x)| ≤ C)

def HasLocallyUniformSchwartzSlices (φ : MinkowskiSpace → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧
  ∀ (R : ℝ), 0 ≤ R → ∀ (k n : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : ℝ), |t| ≤ R → ∀ (x : Fin 3 → ℝ),
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n φ (slicePoint t x)‖ ≤ C

def pauliJordanField (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz)
    (x : MinkowskiSpace) : ℝ :=
  PauliJordan.classicalSolution m hm h (x 0) (WithLp.toLp 2 (fun i : Fin 3 => x i.succ))

end GeometryAndTensors

section StructuralProperties

private theorem minkowskiMat_eq_minkowskiMetric :
    minkowskiMat (d := 4) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiMat, minkowskiDiag, minkowskiMetric]

private theorem isMetricOn_minkowskiMat :
    IsMetricOn (fun _ : MinkowskiSpace => minkowskiMat (d := 4)) Set.univ where
  isOpen := isOpen_univ
  smooth := fun _ _ => contDiffOn_const
  symm := fun _ _ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minkowskiMat, minkowskiDiag]
  det_ne_zero := fun _ _ => by
    rw [minkowskiMat_det_four]
    norm_num

private theorem lorentz_transpose_mul_minkowskiMat (Λ : RestrictedLorentzGroup) :
    Λ.val.transpose * minkowskiMat * Λ.val = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric]
  exact Λ.prop.1

private theorem lorentz_mul_minkowskiMat_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMat * Λ.val.transpose = minkowskiMat := by
  rw [minkowskiMat_eq_minkowskiMetric]
  exact MassShellLorentz.lorentz_transpose_metric Λ

private theorem minkowskiMat_abs_le_one (a b : Fin 4) :
    |minkowskiMat (d := 4) a b| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> simp [minkowskiMat, minkowskiDiag]

private theorem quad_minkowskiMat_expand (u v : MinkowskiSpace) :
    quad minkowskiMat u v =
      -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMat, minkowskiDiag,
    Matrix.of_apply]
  norm_num

private theorem quad_stdTimeVec_stdTimeVec (M : Matrix (Fin 4) (Fin 4) ℝ) :
    quad M stdTimeVec stdTimeVec = M 0 0 := by
  simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, stdTimeVec]

private theorem quad_stdTimeVec_stdNullVec (M : Matrix (Fin 4) (Fin 4) ℝ) :
    quad M stdTimeVec stdNullVec = M 0 0 + M 0 1 := by
  simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, stdTimeVec, stdNullVec]

private theorem quad_stdNullVec_stdNullVec (M : Matrix (Fin 4) (Fin 4) ℝ) :
    quad M stdNullVec stdNullVec = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, stdNullVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem quad_pullbackTensor (g : PoincareGroup)
    (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (z u v : MinkowskiSpace) :
    quad (pullbackTensor g T z) u v =
      quad (T (poincarePoint g z)) (lorentzAction g.2 u) (lorentzAction g.2 v) := by
  simp only [quad, pullbackTensor, lorentzAction]
  calc u ⬝ᵥ ((g.2.valᵀ * T (poincarePoint g z) * g.2.val) *ᵥ v)
      = u ⬝ᵥ (g.2.valᵀ *ᵥ (T (poincarePoint g z) *ᵥ (g.2.val *ᵥ v))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (u ᵥ* g.2.valᵀ) ⬝ᵥ (T (poincarePoint g z) *ᵥ (g.2.val *ᵥ v)) :=
        Matrix.dotProduct_mulVec u g.2.valᵀ _
    _ = (g.2.val *ᵥ u) ⬝ᵥ (T (poincarePoint g z) *ᵥ (g.2.val *ᵥ v)) := by
        rw [Matrix.vecMul_transpose]

private theorem christoffel_minkowskiMat (a b c : Fin 4) (x : MinkowskiSpace) :
    christoffel (fun _ => minkowskiMat (d := 4)) a b c x = 0 := by
  simp [christoffel, pd_const]

private theorem raise_minkowskiMat (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (y : MinkowskiSpace) (d e : Fin 4) :
    raise (fun _ => minkowskiMat (d := 4)) T y d e = minkowskiMat d d * T y d e := by
  simp only [raise, minkowskiMat_inv_four, Matrix.mul_apply]
  rw [Finset.sum_eq_single d]
  · intro b _ hbd
    rw [minkowskiMat_offdiag (Ne.symm hbd), zero_mul]
  · intro hd
    exact absurd (Finset.mem_univ d) hd

private theorem covariantDalembertian_minkowskiMat (φ : MinkowskiSpace → ℝ)
    (x : MinkowskiSpace) :
    covariantDalembertian (fun _ => minkowskiMat (d := 4)) φ x = flatDalembertian φ x := by
  simp only [covariantDalembertian, flatDalembertian, minkowskiMat_inv_four,
    christoffel_minkowskiMat, zero_mul, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · intro b _ hba
    rw [minkowskiMat_offdiag (Ne.symm hba), zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private def poincareLinearEquiv (Λ : RestrictedLorentzGroup) :
    MinkowskiSpace ≃L[ℝ] MinkowskiSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => Λ.val.mulVec x
      invFun := fun x => (Λ⁻¹).val.mulVec x
      map_add' := fun x y => Matrix.mulVec_add Λ.val x y
      map_smul' := fun r x => Matrix.mulVec_smul Λ.val r x
      left_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, inv_mul_cancel,
          RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
          RestrictedLorentzGroup.one_val, Matrix.one_mulVec] }

private theorem poincarePoint_eq_equiv (g : PoincareGroup) (x : MinkowskiSpace) :
    poincarePoint g x = poincareLinearEquiv g.2 x + g.1 := rfl

private theorem poincarePoint_inv_right (g : PoincareGroup) (x : MinkowskiSpace) :
    poincarePoint g (poincarePoint g⁻¹ x) = x := by
  change g.2.val.mulVec ((g.2⁻¹).val.mulVec x + -(g.2⁻¹).val.mulVec g.1) + g.1 = x
  rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val,
    Matrix.one_mulVec, Matrix.one_mulVec]
  abel

private theorem poincarePoint_inv_left (g : PoincareGroup) (x : MinkowskiSpace) :
    poincarePoint g⁻¹ (poincarePoint g x) = x := by
  simpa only [inv_inv] using poincarePoint_inv_right g⁻¹ x

private theorem hasFDerivAt_poincarePoint (g : PoincareGroup) (z : MinkowskiSpace) :
    HasFDerivAt (poincarePoint g) (poincareLinearEquiv g.2).toContinuousLinearMap z :=
  (poincareLinearEquiv g.2).hasFDerivAt.add_const g.1

private theorem contDiff_poincarePoint (g : PoincareGroup) :
    ContDiff ℝ ∞ (poincarePoint g) :=
  (poincareLinearEquiv g.2).contDiff.add contDiff_const

private theorem fderiv_pullbackScalar (g : PoincareGroup) (f : MinkowskiSpace → ℝ)
    (z v : MinkowskiSpace) :
    fderiv ℝ (pullbackScalar g f) z v =
      fderiv ℝ f (poincarePoint g z) (lorentzAction g.2 v) := by
  by_cases hd : DifferentiableAt ℝ f (poincarePoint g z)
  · have hcomp : HasFDerivAt (pullbackScalar g f)
        ((fderiv ℝ f (poincarePoint g z)).comp (poincareLinearEquiv g.2).toContinuousLinearMap)
        z := hd.hasFDerivAt.comp z (hasFDerivAt_poincarePoint g z)
    rw [hcomp.fderiv]
    rfl
  · have hnd : ¬ DifferentiableAt ℝ (pullbackScalar g f) z := by
      intro hc
      have hback : DifferentiableAt ℝ (fun y => pullbackScalar g f (poincarePoint g⁻¹ y))
          (poincarePoint g z) := by
        have hinv := (hasFDerivAt_poincarePoint g⁻¹ (poincarePoint g z)).differentiableAt
        have hpt : poincarePoint g⁻¹ (poincarePoint g z) = z := poincarePoint_inv_left g z
        rw [← hpt] at hc
        exact hc.comp (poincarePoint g z) hinv
      have hfun : (fun y => pullbackScalar g f (poincarePoint g⁻¹ y)) = f := by
        funext y
        exact congrArg f (poincarePoint_inv_right g y)
      rw [hfun] at hback
      exact hd hback
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    simp

private theorem lorentzAction_single (Λ : RestrictedLorentzGroup) (c : Fin 4) :
    lorentzAction Λ (Pi.single c (1 : ℝ)) =
      ∑ α : Fin 4, Λ.val α c • Pi.single α (1 : ℝ) := by
  ext i
  simp only [lorentzAction, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  fin_cases i <;> fin_cases c <;> simp

private theorem pd_pullbackScalar (g : PoincareGroup) (f : MinkowskiSpace → ℝ)
    (c : Fin 4) (z : MinkowskiSpace) :
    pd c (pullbackScalar g f) z =
      ∑ α : Fin 4, g.2.val α c * pd α f (poincarePoint g z) := by
  rw [pd, fderiv_pullbackScalar, lorentzAction_single, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul, pd]

private theorem cauchy_schwarz_three (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
    sq_nonneg (a₂ * b₃ - a₃ * b₂)]

private theorem futureCausal_quad_nonpos {u v : MinkowskiSpace}
    (hu : IsFutureCausal u) (hv : IsFutureCausal v) :
    quad minkowskiMat u v ≤ 0 := by
  rcases hu with ⟨hu0, huq⟩
  rcases hv with ⟨hv0, hvq⟩
  rw [quad_minkowskiMat_expand] at huq hvq ⊢
  have hcs := cauchy_schwarz_three (u 1) (u 2) (u 3) (v 1) (v 2) (v 3)
  have hu_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by linarith
  have hv_sq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by linarith
  have hprod : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ (u 0 * v 0) ^ 2 := by
    have h1 : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤
        u 0 ^ 2 * v 0 ^ 2 :=
      mul_le_mul hu_sq hv_sq (by positivity) (sq_nonneg (u 0))
    nlinarith
  have huv : 0 ≤ u 0 * v 0 := mul_nonneg hu0 hv0
  nlinarith

theorem hasLocallyUniformSliceDecay_of_schwartzSlices
    {φ : MinkowskiSpace → ℝ} (hφ : HasLocallyUniformSchwartzSlices φ) :
    HasLocallyUniformSliceDecay φ := by
  refine ⟨hφ.1, fun R hR => ?_⟩
  obtain ⟨C₀, hC₀, h0⟩ := hφ.2 R hR 3 0
  obtain ⟨C₁, hC₁, h1⟩ := hφ.2 R hR 3 1
  obtain ⟨C₂, hC₂, h2⟩ := hφ.2 R hR 3 2
  refine ⟨max C₀ (max C₁ C₂), le_trans hC₀ (le_max_left _ _), fun t ht x => ?_⟩
  have hw : 0 ≤ (1 + ‖x‖) ^ 3 := pow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) 3
  refine ⟨?_, fun a => ?_, fun a b => ?_⟩
  · have hval : |φ (slicePoint t x)| = ‖iteratedFDeriv ℝ 0 φ (slicePoint t x)‖ := by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    rw [hval]
    exact (h0 t ht x).trans (le_max_left _ _)
  · have hle : |pd a φ (slicePoint t x)| ≤ ‖iteratedFDeriv ℝ 1 φ (slicePoint t x)‖ := by
      rw [pd, norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
      have hsingle : ‖(Pi.single a (1 : ℝ) : MinkowskiSpace)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hia : i = a
        · subst hia; simp
        · simp [Pi.single_eq_of_ne hia]
      exact ((fderiv ℝ φ (slicePoint t x)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hsingle)
    exact (mul_le_mul_of_nonneg_left hle hw).trans
      ((h1 t ht x).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hle : |pd a (pd b φ) (slicePoint t x)| ≤ ‖iteratedFDeriv ℝ 2 φ (slicePoint t x)‖ := by
      have hpd2 : pd a (pd b φ) (slicePoint t x) =
          iteratedFDeriv ℝ 2 φ (slicePoint t x) ![Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)] := by
        rw [iteratedFDeriv_two_apply]
        have hfderiv_smooth : DifferentiableAt ℝ (fderiv ℝ φ) (slicePoint t x) :=
          ((contDiff_infty_iff_fderiv.mp hφ.1).2.differentiable (by simp)) (slicePoint t x)
        have hclm := hfderiv_smooth.hasFDerivAt.clm_apply
          (hasFDerivAt_const (Pi.single b (1 : ℝ)) (slicePoint t x))
        have hfun : (fun y => fderiv ℝ φ y (Pi.single b (1 : ℝ))) = pd b φ := rfl
        rw [hfun] at hclm
        rw [pd, hclm.fderiv]
        simp [ContinuousLinearMap.flip_apply]
      rw [hpd2, ← Real.norm_eq_abs]
      have hsingle (c : Fin 4) : ‖(Pi.single c (1 : ℝ) : MinkowskiSpace)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases hic : i = c
        · subst hic; simp
        · simp [Pi.single_eq_of_ne hic]
      have hprod :
          ∏ i : Fin 2, ‖(![Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)] i : MinkowskiSpace)‖ ≤ 1 := by
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc ‖(Pi.single a (1 : ℝ) : MinkowskiSpace)‖ * ‖(Pi.single b (1 : ℝ) : MinkowskiSpace)‖
            ≤ 1 * 1 := mul_le_mul (hsingle a) (hsingle b) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact ((iteratedFDeriv ℝ 2 φ (slicePoint t x)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hprod)
    exact (mul_le_mul_of_nonneg_left hle hw).trans
      ((h2 t ht x).trans ((le_max_right _ _).trans (le_max_right _ _)))

private theorem pd_scalarKinetic_minkowski
    {φ : MinkowskiSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : MinkowskiSpace) (c : Fin 4) :
    pd c (scalarKinetic (fun _ => minkowskiMat) φ) z =
      1 / 2 * ∑ i : Fin 4, ∑ j : Fin 4,
        minkowskiMat i j * (pd c (pd i φ) z * pd j φ z + pd i φ z * pd c (pd j φ) z) := by
  have hdiff_pd (i : Fin 4) : DifferentiableAt ℝ (pd i φ) z :=
    differentiableAt_of_smoothOn isOpen_univ
      (smooth_pd isOpen_univ hφ.contDiffOn i) (mem_univ z)
  have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat := minkowskiMat_inv_four
  have hfun : scalarKinetic (fun _ => minkowskiMat) φ =
      fun y => 1 / 2 * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ y * pd j φ y) := by
    funext y; unfold scalarKinetic; simp only [hinv]
  have hd_term (i j : Fin 4) :
      DifferentiableAt ℝ (fun y => minkowskiMat i j * (pd i φ y * pd j φ y)) z :=
    ((hdiff_pd i).mul (hdiff_pd j)).const_mul _
  have hd_inner (i : Fin 4) : DifferentiableAt ℝ
      (fun y => ∑ j : Fin 4, minkowskiMat i j * (pd i φ y * pd j φ y)) z :=
    DifferentiableAt.fun_sum fun j _ => hd_term i j
  have hd_outer : DifferentiableAt ℝ
      (fun y => ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ y * pd j φ y)) z :=
    DifferentiableAt.fun_sum fun i _ => hd_inner i
  rw [hfun, pd_const_mul (1 / 2) hd_outer]; congr 1
  rw [pd_sum Finset.univ fun i _ => hd_inner i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum Finset.univ fun j _ => hd_term i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmul_ij : DifferentiableAt ℝ (fun y => pd i φ y * pd j φ y) z :=
    (hdiff_pd i).mul (hdiff_pd j)
  rw [pd_const_mul (minkowskiMat i j) hmul_ij, pd_mul (hdiff_pd i) (hdiff_pd j)]

private theorem pd_canonicalScalarPotential
    (M : ℝ) {φ : MinkowskiSpace → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : MinkowskiSpace) (c : Fin 4) :
    pd c (fun y => canonicalScalarPotential M (φ y)) z = M ^ 2 * φ z * pd c φ z := by
  have hV : ContDiff ℝ ∞ (canonicalScalarPotential M) := by
    unfold canonicalScalarPotential
    fun_prop
  have hdiff_φ : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
  rw [pd_comp_real hV hdiff_φ c]
  have hdV : deriv (canonicalScalarPotential M) (φ z) = M ^ 2 * φ z := by
    have h1 : HasDerivAt (canonicalScalarPotential M) (M ^ 2 * (2 * (φ z) ^ 1) / 2) (φ z) := by
      unfold canonicalScalarPotential
      exact ((hasDerivAt_pow 2 (φ z)).const_mul (M ^ 2)).div_const 2
    rw [h1.deriv]; ring
  rw [hdV]

theorem canonicalScalarStressEnergy_sliceDecay
    {M : ℝ} {φ : MinkowskiSpace → ℝ} (hφ : HasLocallyUniformSliceDecay φ) :
    HasLocallyUniformTensorSliceDecay (canonicalScalarStressEnergy M φ) := by
  have hV : ContDiff ℝ ∞ (canonicalScalarPotential M) := by
    unfold canonicalScalarPotential
    fun_prop
  have hsmooth : Smooth Set.univ (canonicalScalarStressEnergy M φ) :=
    scalarStressEnergy_smooth isMetricOn_minkowskiMat hφ.1.contDiffOn hV
  refine ⟨fun a b => (contDiffOn_univ.mp (hsmooth a b)).of_le (by simp), fun R hR => ?_⟩
  obtain ⟨C, hC, hb⟩ := hφ.2 R hR
  refine ⟨(18 + M ^ 2) * C ^ 2, by positivity, fun t ht x a b c => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have h1pos : (0 : ℝ) < 1 + ‖x‖ := lt_of_lt_of_le zero_lt_one h1
  have hpow3 : (0 : ℝ) ≤ (1 + ‖x‖) ^ 3 := pow_nonneg h1pos.le 3
  have hpow6 : (0 : ℝ) ≤ (1 + ‖x‖) ^ 6 := pow_nonneg h1pos.le 6
  have hpow : (1 + ‖x‖) ^ 5 ≤ (1 + ‖x‖) ^ 6 :=
    pow_le_pow_right₀ h1 (by decide : 5 ≤ 6)
  have hpt := hb t ht x
  set z := slicePoint t x
  have hφb : (1 + ‖x‖) ^ 3 * |φ z| ≤ C := hpt.1
  have hd1 (i : Fin 4) : (1 + ‖x‖) ^ 3 * |pd i φ z| ≤ C := hpt.2.1 i
  have hd2 (i j : Fin 4) : (1 + ‖x‖) ^ 3 * |pd i (pd j φ) z| ≤ C := hpt.2.2 i j
  have hmul_bound {u v : ℝ} (hu : (1 + ‖x‖) ^ 3 * |u| ≤ C) (hv : (1 + ‖x‖) ^ 3 * |v| ≤ C) :
      (1 + ‖x‖) ^ 6 * |u * v| ≤ C ^ 2 := by
    calc (1 + ‖x‖) ^ 6 * |u * v|
        = ((1 + ‖x‖) ^ 3 * |u|) * ((1 + ‖x‖) ^ 3 * |v|) := by rw [abs_mul]; ring
      _ ≤ C * C := mul_le_mul hu hv (mul_nonneg hpow3 (abs_nonneg v)) hC
      _ = C ^ 2 := by ring
  have hkin_bound : (1 + ‖x‖) ^ 6 * |scalarKinetic (fun _ => minkowskiMat) φ z| ≤ 8 * C ^ 2 := by
    have hexp : scalarKinetic (fun _ => minkowskiMat) φ z =
        1 / 2 * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ z * pd j φ z) := by
      have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat := minkowskiMat_inv_four
      unfold scalarKinetic
      simp only [hinv]
    rw [hexp, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : (1 + ‖x‖) ^ 6 *
        |∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ z * pd j φ z)| ≤ 16 * C ^ 2 := by
      have htri : |∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ z * pd j φ z)| ≤
          ∑ i : Fin 4, ∑ j : Fin 4, |pd i φ z * pd j φ z| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (minkowskiMat_abs_le_one i j)
      calc (1 + ‖x‖) ^ 6 *
            |∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (pd i φ z * pd j φ z)|
          ≤ (1 + ‖x‖) ^ 6 * ∑ i : Fin 4, ∑ j : Fin 4, |pd i φ z * pd j φ z| :=
            mul_le_mul_of_nonneg_left htri hpow6
        _ = ∑ i : Fin 4, ∑ j : Fin 4, (1 + ‖x‖) ^ 6 * |pd i φ z * pd j φ z| := by
            simp only [Finset.mul_sum]
        _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, C ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              hmul_bound (hd1 i) (hd1 j)
        _ = 16 * C ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
            ring
    linarith
  have hpot_bound : (1 + ‖x‖) ^ 6 * |canonicalScalarPotential M (φ z)| ≤ (M ^ 2 / 2) * C ^ 2 := by
    have hpot : |canonicalScalarPotential M (φ z)| = (M ^ 2 / 2) * |φ z * φ z| := by
      unfold canonicalScalarPotential
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg M),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), sq (φ z)]
      ring
    rw [hpot]
    calc (1 + ‖x‖) ^ 6 * ((M ^ 2 / 2) * |φ z * φ z|)
        = (M ^ 2 / 2) * ((1 + ‖x‖) ^ 6 * |φ z * φ z|) := by ring
      _ ≤ (M ^ 2 / 2) * C ^ 2 :=
        mul_le_mul_of_nonneg_left (hmul_bound hφb hφb) (div_nonneg (sq_nonneg M) zero_le_two)
  constructor
  · have hT : (1 + ‖x‖) ^ 6 * |canonicalScalarStressEnergy M φ z a b| ≤
        (9 + M ^ 2 / 2) * C ^ 2 := by
      set u1 : ℝ := pd a φ z * pd b φ z
      set u2 : ℝ := scalarKinetic (fun _ => minkowskiMat) φ z
      set u3 : ℝ := canonicalScalarPotential M (φ z)
      have hval : canonicalScalarStressEnergy M φ z a b = u1 - minkowskiMat a b * (u2 + u3) := rfl
      have htri : |u1 - minkowskiMat a b * (u2 + u3)| ≤ |u1| + (|u2| + |u3|) := by
        rw [sub_eq_add_neg]
        refine (abs_add_le u1 _).trans ?_
        rw [abs_neg]
        exact add_le_add le_rfl (by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (minkowskiMat_abs_le_one a b)).trans
            (abs_add_le u2 u3))
      rw [hval]
      calc (1 + ‖x‖) ^ 6 * |u1 - minkowskiMat a b * (u2 + u3)|
          ≤ (1 + ‖x‖) ^ 6 * |u1| + ((1 + ‖x‖) ^ 6 * |u2| + (1 + ‖x‖) ^ 6 * |u3|) := by
            have := mul_le_mul_of_nonneg_left htri hpow6; linarith
        _ ≤ C ^ 2 + (8 * C ^ 2 + (M ^ 2 / 2) * C ^ 2) :=
            add_le_add (hmul_bound (hd1 a) (hd1 b)) (add_le_add hkin_bound hpot_bound)
        _ = (9 + M ^ 2 / 2) * C ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans
      (hT.trans (by nlinarith [sq_nonneg M, sq_nonneg C]))
  · have hdiff_pd (i : Fin 4) : DifferentiableAt ℝ (pd i φ) z :=
      differentiableAt_of_smoothOn isOpen_univ
        (smooth_pd isOpen_univ hφ.1.contDiffOn i) (mem_univ z)
    have hpd_kin := pd_scalarKinetic_minkowski hφ.1 z c
    have hpd_pot := pd_canonicalScalarPotential M hφ.1 z c
    have hpd_T : pd c (fun y => canonicalScalarStressEnergy M φ y a b) z =
        (pd c (pd a φ) z * pd b φ z + pd a φ z * pd c (pd b φ) z) -
          minkowskiMat a b * (pd c (scalarKinetic (fun _ => minkowskiMat) φ) z +
            pd c (fun y => canonicalScalarPotential M (φ y)) z) := by
      have hks : DifferentiableAt ℝ (fun y => scalarKinetic (fun _ => minkowskiMat) φ y) z :=
        differentiableAt_of_smoothOn isOpen_univ
          (scalarKinetic_smooth isMetricOn_minkowskiMat hφ.1.contDiffOn) (mem_univ z)
      have hps : DifferentiableAt ℝ (fun y => canonicalScalarPotential M (φ y)) z :=
        differentiableAt_of_smoothOn isOpen_univ
          (hV.comp_contDiffOn hφ.1.contDiffOn) (mem_univ z)
      have hd1ab : DifferentiableAt ℝ (fun y => pd a φ y * pd b φ y) z :=
        (hdiff_pd a).mul (hdiff_pd b)
      have hdsum : DifferentiableAt ℝ (fun y =>
          scalarKinetic (fun _ => minkowskiMat) φ y + canonicalScalarPotential M (φ y)) z :=
        hks.add hps
      have hd2ab : DifferentiableAt ℝ (fun y => minkowskiMat a b *
          (scalarKinetic (fun _ => minkowskiMat) φ y + canonicalScalarPotential M (φ y))) z :=
        hdsum.const_mul _
      change pd c (fun y => pd a φ y * pd b φ y - minkowskiMat a b *
          (scalarKinetic (fun _ => minkowskiMat) φ y + canonicalScalarPotential M (φ y))) z = _
      rw [pd_sub hd1ab hd2ab, pd_mul (hdiff_pd a) (hdiff_pd b), pd_const_mul _ hdsum,
        pd_add hks hps]
    have hpd_kin_b : (1 + ‖x‖) ^ 6 * |pd c (scalarKinetic (fun _ => minkowskiMat) φ) z| ≤
        16 * C ^ 2 := by
      rw [hpd_kin, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri : |∑ i : Fin 4, ∑ j : Fin 4,
          minkowskiMat i j * (pd c (pd i φ) z * pd j φ z + pd i φ z * pd c (pd j φ) z)| ≤
          ∑ i : Fin 4, ∑ j : Fin 4,
            (|pd c (pd i φ) z * pd j φ z| + |pd i φ z * pd c (pd j φ) z|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (minkowskiMat_abs_le_one i j)).trans
              (abs_add_le _ _)))
      have hsum : (1 + ‖x‖) ^ 6 * |∑ i : Fin 4, ∑ j : Fin 4,
          minkowskiMat i j * (pd c (pd i φ) z * pd j φ z + pd i φ z * pd c (pd j φ) z)| ≤
          32 * C ^ 2 := by
        calc _ ≤ (1 + ‖x‖) ^ 6 * ∑ i : Fin 4, ∑ j : Fin 4,
                (|pd c (pd i φ) z * pd j φ z| + |pd i φ z * pd c (pd j φ) z|) :=
              mul_le_mul_of_nonneg_left htri hpow6
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ((1 + ‖x‖) ^ 6 * |pd c (pd i φ) z * pd j φ z| +
                (1 + ‖x‖) ^ 6 * |pd i φ z * pd c (pd j φ) z|) := by
              simp only [Finset.mul_sum, mul_add]
          _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (C ^ 2 + C ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                add_le_add (hmul_bound (hd2 c i) (hd1 j)) (hmul_bound (hd1 i) (hd2 c j))
          _ = 32 * C ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num; ring
      linarith
    have hpd_pot_b : (1 + ‖x‖) ^ 6 * |pd c (fun y => canonicalScalarPotential M (φ y)) z| ≤
        M ^ 2 * C ^ 2 := by
      rw [hpd_pot, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg M)]
      calc (1 + ‖x‖) ^ 6 * (M ^ 2 * |φ z * pd c φ z|)
          = M ^ 2 * ((1 + ‖x‖) ^ 6 * |φ z * pd c φ z|) := by ring
        _ ≤ M ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_left (hmul_bound hφb (hd1 c)) (sq_nonneg M)
    have h6 : (1 + ‖x‖) ^ 6 * |pd c (fun y => canonicalScalarStressEnergy M φ y a b) z| ≤
        (18 + M ^ 2) * C ^ 2 := by
      set v1 : ℝ := pd c (pd a φ) z * pd b φ z
      set v2 : ℝ := pd a φ z * pd c (pd b φ) z
      set v3 : ℝ := pd c (scalarKinetic (fun _ => minkowskiMat) φ) z
      set v4 : ℝ := pd c (fun y => canonicalScalarPotential M (φ y)) z
      rw [hpd_T]
      have htri : |(v1 + v2) - minkowskiMat a b * (v3 + v4)| ≤ (|v1| + |v2|) + (|v3| + |v4|) := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le v1 v2) ?_)
        rw [abs_neg, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (minkowskiMat_abs_le_one a b)).trans
          (abs_add_le v3 v4)
      calc (1 + ‖x‖) ^ 6 * |(v1 + v2) - minkowskiMat a b * (v3 + v4)|
          ≤ ((1 + ‖x‖) ^ 6 * |v1| + (1 + ‖x‖) ^ 6 * |v2|) +
            ((1 + ‖x‖) ^ 6 * |v3| + (1 + ‖x‖) ^ 6 * |v4|) := by
            have := mul_le_mul_of_nonneg_left htri hpow6; linarith
        _ ≤ (C ^ 2 + C ^ 2) + (16 * C ^ 2 + M ^ 2 * C ^ 2) :=
            add_le_add (add_le_add (hmul_bound (hd2 c a) (hd1 b)) (hmul_bound (hd1 a) (hd2 c b)))
              (add_le_add hpd_kin_b hpd_pot_b)
        _ = (18 + M ^ 2) * C ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans h6

theorem canonicalScalarStressEnergy_symm
    (M : ℝ) (φ : MinkowskiSpace → ℝ) (x : MinkowskiSpace) :
    (canonicalScalarStressEnergy M φ x)ᵀ = canonicalScalarStressEnergy M φ x :=
  scalarStressEnergy_symm isMetricOn_minkowskiMat φ (canonicalScalarPotential M) (mem_univ x)

theorem canonicalScalarStressEnergy_quad_null
    (M : ℝ) (φ : MinkowskiSpace → ℝ) (x k : MinkowskiSpace)
    (hk : quad minkowskiMat k k = 0) :
    quad (canonicalScalarStressEnergy M φ x) k k = (∑ a : Fin 4, k a * pd a φ x) ^ 2 := by
  set K := scalarKinetic (fun _ => minkowskiMat) φ x + canonicalScalarPotential M (φ x)
  have h1 : quad (canonicalScalarStressEnergy M φ x) k k =
      (∑ a : Fin 4, ∑ b : Fin 4, k a * (pd a φ x * pd b φ x) * k b) -
        quad minkowskiMat k k * K := by
    simp only [quad, dotProduct, Matrix.mulVec, canonicalScalarStressEnergy, scalarStressEnergy,
      Matrix.of_apply, K]
    simp only [Fin.sum_univ_four]
    ring
  rw [h1, hk, zero_mul, sub_zero]
  simp only [Fin.sum_univ_four]
  ring

theorem flatConserved_iff_divergence_zero
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} :
    FlatConserved T ↔
      ∀ (x : MinkowskiSpace) (ν : Fin 4),
        divergence (fun _ => minkowskiMat) T ν x = 0 := by
  have hterm (x : MinkowskiSpace) (ν d : Fin 4) :
      pd d (fun y => raise (fun _ => minkowskiMat (d := 4)) T y d ν) x =
        minkowskiMat d d * pd d (fun y => T y d ν) x := by
    have hfun : (fun y => raise (fun _ => minkowskiMat (d := 4)) T y d ν) =
        fun y => minkowskiMat d d * T y d ν := funext fun y => raise_minkowskiMat T y d ν
    rw [hfun]
    fin_cases d
    · dsimp only
      have h0 : minkowskiMat (d := 4) 0 0 = -1 := by simp [minkowskiMat, minkowskiDiag]
      change pd (0 : Fin 4) (fun y => minkowskiMat (d := 4) 0 0 * T y 0 ν) x =
        minkowskiMat (d := 4) 0 0 * pd 0 (fun y => T y 0 ν) x
      rw [h0]
      have hneg : (fun y => (-1 : ℝ) * T y 0 ν) = -(fun y => T y 0 ν) := by
        funext y; simp
      rw [pd, hneg, fderiv_neg]
      change -(pd 0 (fun y => T y 0 ν) x) = (-1 : ℝ) * pd 0 (fun y => T y 0 ν) x
      ring
    · dsimp only
      have h1 : minkowskiMat (d := 4) 1 1 = 1 := by simp [minkowskiMat, minkowskiDiag]
      change pd (1 : Fin 4) (fun y => minkowskiMat (d := 4) 1 1 * T y 1 ν) x =
        minkowskiMat (d := 4) 1 1 * pd 1 (fun y => T y 1 ν) x
      rw [h1]
      simp [one_mul]
    · dsimp only
      have h2 : minkowskiMat (d := 4) 2 2 = 1 := by simp [minkowskiMat, minkowskiDiag]
      change pd (2 : Fin 4) (fun y => minkowskiMat (d := 4) 2 2 * T y 2 ν) x =
        minkowskiMat (d := 4) 2 2 * pd 2 (fun y => T y 2 ν) x
      rw [h2]
      simp [one_mul]
    · dsimp only
      have h3 : minkowskiMat (d := 4) 3 3 = 1 := by simp [minkowskiMat, minkowskiDiag]
      change pd (3 : Fin 4) (fun y => minkowskiMat (d := 4) 3 3 * T y 3 ν) x =
        minkowskiMat (d := 4) 3 3 * pd 3 (fun y => T y 3 ν) x
      rw [h3]
      simp [one_mul]
  have hdiv (x : MinkowskiSpace) (ν : Fin 4) :
      divergence (fun _ => minkowskiMat) T ν x =
        ∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => T y μ ν) x := by
    simp only [divergence, christoffel_minkowskiMat, zero_mul, Finset.sum_const_zero, add_zero,
      sub_zero]
    exact Finset.sum_congr rfl fun μ _ => hterm x ν μ
  simp only [FlatConserved, hdiv]

theorem canonicalScalarStressEnergy_conserved
    {M : ℝ} {φ : MinkowskiSpace → ℝ} (hkg : IsKleinGordonSolution M φ) :
    FlatConserved (canonicalScalarStressEnergy M φ) := by
  rw [flatConserved_iff_divergence_zero]
  have hV : ContDiff ℝ ∞ (canonicalScalarPotential M) := by
    unfold canonicalScalarPotential
    fun_prop
  have heom : ∀ x ∈ (Set.univ : Set MinkowskiSpace),
      covariantDalembertian (fun _ => minkowskiMat) φ x =
        deriv (canonicalScalarPotential M) (φ x) := by
    intro x _
    rw [covariantDalembertian_minkowskiMat, hkg.2 x]
    have h1 : HasDerivAt (canonicalScalarPotential M) (M ^ 2 * (2 * (φ x) ^ 1) / 2) (φ x) := by
      unfold canonicalScalarPotential
      exact ((hasDerivAt_pow 2 (φ x)).const_mul (M ^ 2)).div_const 2
    rw [h1.deriv]
    ring
  intro x ν
  exact scalarStressEnergy_conserved_on_shell isMetricOn_minkowskiMat hkg.1.contDiffOn hV heom
    x (mem_univ x) ν

theorem canonicalScalarStressEnergy_dominantEnergyCondition
    (M : ℝ) (φ : MinkowskiSpace → ℝ) :
    SatisfiesDominantEnergyCondition (canonicalScalarStressEnergy M φ) := by
  intro x u v hu hv
  set g : MinkowskiSpace := fun a => pd a φ x
  set K : ℝ := (1 / 2 : ℝ) * quad minkowskiMat g g
  set W : ℝ := canonicalScalarPotential M (φ x)
  have hW : 0 ≤ W := by
    unfold W canonicalScalarPotential
    positivity
  have hKeq : scalarKinetic (fun _ => minkowskiMat) φ x = K := by
    have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat := minkowskiMat_inv_four
    unfold scalarKinetic
    rw [hinv]
    dsimp only [K]
    rw [quad_minkowskiMat_expand]
    simp only [g, Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply]
    norm_num
  have hηg (a : Fin 4) : minkowskiMat.mulVec g a = minkowskiMat a a * g a := by
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, minkowskiMat, minkowskiDiag]
  let J : MinkowskiSpace := fun a =>
    -(u ⬝ᵥ g) * (minkowskiMat.mulVec g a) + K * u a
  have hJ0 : 0 ≤ J 0 := by
    have hηg0 : minkowskiMat.mulVec g 0 = -g 0 := by
      rw [hηg 0]
      simp [minkowskiMat, minkowskiDiag]
    have hJ0_exp : J 0 =
        (1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) * u 0 +
          g 0 * (u 1 * g 1 + u 2 * g 2 + u 3 * g 3) := by
      simp only [J, hηg0, K, quad_minkowskiMat_expand, dotProduct, Fin.sum_univ_four]
      ring
    rw [hJ0_exp]
    rcases hu with ⟨hu0, huq⟩
    rw [quad_minkowskiMat_expand] at huq
    have hcs := cauchy_schwarz_three (u 1) (u 2) (u 3) (g 1) (g 2) (g 3)
    have hu_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 ≤ u 0 ^ 2 := by linarith
    have hgs : 0 ≤ g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2 := by positivity
    have hsq : (u 1 * g 1 + u 2 * g 2 + u 3 * g 3) ^ 2 ≤
        u 0 ^ 2 * (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_right hu_sq hgs)
    have hmid : (g 0 * (u 1 * g 1 + u 2 * g 2 + u 3 * g 3)) ^ 2 ≤
        ((1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) * u 0) ^ 2 := by
      have ham : g 0 ^ 2 * (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) ≤
          ((1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (g 0 ^ 2 - (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2))]
      calc (g 0 * (u 1 * g 1 + u 2 * g 2 + u 3 * g 3)) ^ 2
          = g 0 ^ 2 * (u 1 * g 1 + u 2 * g 2 + u 3 * g 3) ^ 2 := by ring
        _ ≤ g 0 ^ 2 * (u 0 ^ 2 * (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg (g 0))
        _ = u 0 ^ 2 * (g 0 ^ 2 * (g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2)) := by ring
        _ ≤ u 0 ^ 2 * ((1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left ham (sq_nonneg (u 0))
        _ = ((1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) * u 0) ^ 2 := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) * u 0 := by positivity
    nlinarith
  have hJq : quad minkowskiMat J J ≤ 0 := by
    have hcalc : quad minkowskiMat J J = K ^ 2 * quad minkowskiMat u u := by
      rw [quad_minkowskiMat_expand, quad_minkowskiMat_expand]
      simp only [J, hηg, K]
      rw [quad_minkowskiMat_expand]
      simp only [dotProduct, Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply]
      norm_num
      ring
    rw [hcalc]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg K) hu.2
  have hJfc : IsFutureCausal J := ⟨hJ0, hJq⟩
  have hJv : quad minkowskiMat J v ≤ 0 := futureCausal_quad_nonpos hJfc hv
  have huv : quad minkowskiMat u v ≤ 0 := futureCausal_quad_nonpos hu hv
  have hT_eq : quad (canonicalScalarStressEnergy M φ x) u v =
      -quad minkowskiMat J v - quad minkowskiMat u v * W := by
    have hT_exp : quad (canonicalScalarStressEnergy M φ x) u v =
        (u ⬝ᵥ g) * (v ⬝ᵥ g) - quad minkowskiMat u v * (K + W) := by
      simp only [canonicalScalarStressEnergy, scalarStressEnergy, hKeq, W, K, g,
        quad, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four]
      ring
    have hJv_exp : quad minkowskiMat J v = -((u ⬝ᵥ g) * (v ⬝ᵥ g)) + K * quad minkowskiMat u v := by
      rw [quad_minkowskiMat_expand, quad_minkowskiMat_expand]
      simp only [J, hηg]
      simp only [dotProduct, Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply]
      norm_num
      ring
    linarith
  rw [hT_eq]
  have hWterm : 0 ≤ -quad minkowskiMat u v * W := by nlinarith
  linarith

theorem isFutureCausal_lorentzAction
    (Λ : RestrictedLorentzGroup) {u : MinkowskiSpace} (hu : IsFutureCausal u) :
    IsFutureCausal (lorentzAction Λ u) := by
  constructor
  · have hrow : -(Λ.val 0 0) ^ 2 + Λ.val 0 1 ^ 2 + Λ.val 0 2 ^ 2 + Λ.val 0 3 ^ 2 = -1 := by
      have h00 := congrFun (congrFun (lorentz_mul_minkowskiMat_transpose Λ) 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        minkowskiMat, minkowskiDiag, Matrix.of_apply] at h00
      norm_num at h00
      linarith
    let w : MinkowskiSpace := ![Λ.val 0 0, -Λ.val 0 1, -Λ.val 0 2, -Λ.val 0 3]
    have hw : IsFutureCausal w := by
      constructor
      · exact Λ.prop.2.2.le
      · rw [quad_minkowskiMat_expand]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith
    have hwu := futureCausal_quad_nonpos hw hu
    rw [quad_minkowskiMat_expand] at hwu
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwu
    simp only [lorentzAction, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    linarith
  · have hq : quad minkowskiMat (lorentzAction Λ u) (lorentzAction Λ u) =
        quad minkowskiMat u u := by
      calc quad minkowskiMat (lorentzAction Λ u) (lorentzAction Λ u)
          = (Λ.val *ᵥ u) ⬝ᵥ (minkowskiMat *ᵥ (Λ.val *ᵥ u)) := rfl
        _ = (u ᵥ* Λ.valᵀ) ⬝ᵥ (minkowskiMat *ᵥ (Λ.val *ᵥ u)) := by
            rw [← Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Λ.valᵀ *ᵥ (minkowskiMat *ᵥ (Λ.val *ᵥ u))) :=
            (Matrix.dotProduct_mulVec u Λ.valᵀ _).symm
        _ = u ⬝ᵥ ((Λ.valᵀ * minkowskiMat * Λ.val) *ᵥ u) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = quad minkowskiMat u u := by
            rw [lorentz_transpose_mul_minkowskiMat]
            rfl
    rw [hq]
    exact hu.2

theorem pullbackTensor_symm
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x) (z : MinkowskiSpace) :
    (pullbackTensor g T z)ᵀ = pullbackTensor g T z := by
  simp only [pullbackTensor, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsym (poincarePoint g z), Matrix.mul_assoc]

theorem pullbackTensor_conserved
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdiff : ∀ a b : Fin 4, Differentiable ℝ (fun x => T x a b))
    (hcons : FlatConserved T) :
    FlatConserved (pullbackTensor g T) := by
  intro z ν
  have hcomp_pd (μ : Fin 4) :
      pd μ (fun y => pullbackTensor g T y μ ν) z =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          g.2.val α μ * g.2.val β ν * g.2.val γ μ *
            pd γ (fun y => T y α β) (poincarePoint g z) := by
    have hfun : (fun y => pullbackTensor g T y μ ν) =
        fun y => ∑ α : Fin 4, ∑ β : Fin 4,
          (g.2.val α μ * g.2.val β ν) * pullbackScalar g (fun w => T w α β) y := by
      funext y
      simp only [pullbackTensor, pullbackScalar, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      ring
    have hd_pull (α β : Fin 4) :
        DifferentiableAt ℝ (pullbackScalar g (fun w => T w α β)) z :=
      (hdiff α β (poincarePoint g z)).comp z (hasFDerivAt_poincarePoint g z).differentiableAt
    rw [hfun, pd_sum Finset.univ fun α _ => DifferentiableAt.fun_sum fun β _ =>
      (hd_pull α β).const_mul _]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_sum Finset.univ fun β _ => (hd_pull α β).const_mul _]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pd_const_mul _ (hd_pull α β), pd_pullbackScalar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have hηΛ (α γ : Fin 4) :
      (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) = minkowskiMat α γ := by
    have h := congrFun (congrFun (lorentz_mul_minkowskiMat_transpose g.2) α) γ
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · ring
    · intro k _ hk
      rw [minkowskiMat_offdiag hk, mul_zero]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  calc ∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => pullbackTensor g T y μ ν) z
      = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          (minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) *
            (g.2.val β ν * pd γ (fun y => T y α β) (poincarePoint g z)) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hcomp_pd μ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => by ring
    _ = ∑ β : Fin 4, g.2.val β ν *
          (∑ α : Fin 4, ∑ γ : Fin 4,
            (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) *
              pd γ (fun y => T y α β) (poincarePoint g z)) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        calc ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ) *
                (g.2.val β ν * pd γ (fun y => T y α β) (poincarePoint g z))
            = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ) *
                  (g.2.val β ν * pd γ (fun y => T y α β) (poincarePoint g z)) :=
              Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4,
                minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ) *
                  (g.2.val β ν * pd γ (fun y => T y α β) (poincarePoint g z)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4,
                minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ) *
                  (g.2.val β ν * pd γ (fun y => T y α β) (poincarePoint g z)) :=
              Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ μ : Fin 4,
                g.2.val β ν *
                  (minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ) *
                    pd γ (fun y => T y α β) (poincarePoint g z)) := by
              refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun μ _ => by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun β _ => ?_
        have hinner :
            (∑ α : Fin 4, ∑ γ : Fin 4,
              (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) *
                pd γ (fun y => T y α β) (poincarePoint g z)) = 0 := by
          have hcollapse :
              (∑ α : Fin 4, ∑ γ : Fin 4,
                (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) *
                  pd γ (fun y => T y α β) (poincarePoint g z)) =
              ∑ α : Fin 4, minkowskiMat α α * pd α (fun y => T y α β) (poincarePoint g z) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_eq_single α]
            · rw [hηΛ α α]
            · intro γ _ hγα
              rw [hηΛ α γ, minkowskiMat_offdiag (Ne.symm hγα), zero_mul]
            · intro hα
              exact absurd (Finset.mem_univ α) hα
          rw [hcollapse]
          exact hcons (poincarePoint g z) β
        rw [hinner, mul_zero]

theorem pullbackTensor_dominantEnergyCondition
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : SatisfiesDominantEnergyCondition T) :
    SatisfiesDominantEnergyCondition (pullbackTensor g T) := by
  intro z u v hu hv
  rw [quad_pullbackTensor]
  exact hdec (poincarePoint g z) (lorentzAction g.2 u) (lorentzAction g.2 v)
    (isFutureCausal_lorentzAction g.2 hu) (isFutureCausal_lorentzAction g.2 hv)

theorem pullbackScalar_kleinGordon
    (g : PoincareGroup) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ) :
    IsKleinGordonSolution M (pullbackScalar g φ) := by
  refine ⟨hkg.1.comp (contDiff_poincarePoint g), fun z => ?_⟩
  have hpd_diff (α : Fin 4) : Differentiable ℝ (pd α φ) := fun y =>
    differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ hkg.1.contDiffOn α) (mem_univ y)
  have h2 (μ : Fin 4) :
      pd μ (pd μ (pullbackScalar g φ)) z =
        ∑ α : Fin 4, ∑ γ : Fin 4,
          g.2.val α μ * g.2.val γ μ * pd γ (pd α φ) (poincarePoint g z) := by
    have hfun : pd μ (pullbackScalar g φ) =
        fun y => ∑ α : Fin 4, g.2.val α μ * pullbackScalar g (pd α φ) y :=
      funext fun y => pd_pullbackScalar g φ μ y
    have hd_pull (α : Fin 4) : DifferentiableAt ℝ (pullbackScalar g (pd α φ)) z :=
      (hpd_diff α (poincarePoint g z)).comp z (hasFDerivAt_poincarePoint g z).differentiableAt
    rw [hfun, pd_sum Finset.univ fun α _ => (hd_pull α).const_mul _]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd_const_mul _ (hd_pull α), pd_pullbackScalar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have hηΛ (α γ : Fin 4) :
      (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) = minkowskiMat α γ := by
    have h := congrFun (congrFun (lorentz_mul_minkowskiMat_transpose g.2) α) γ
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ]
    · ring
    · intro k _ hk
      rw [minkowskiMat_offdiag hk, mul_zero]
    · intro hμ
      exact absurd (Finset.mem_univ μ) hμ
  have hbox : flatDalembertian (pullbackScalar g φ) z =
      flatDalembertian φ (poincarePoint g z) := by
    unfold flatDalembertian
    simp_rw [h2, Finset.mul_sum]
    have hswap :
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
          minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ * pd γ (pd α φ) (poincarePoint g z))) =
        ∑ α : Fin 4, ∑ γ : Fin 4,
          (∑ μ : Fin 4, minkowskiMat μ μ * (g.2.val α μ * g.2.val γ μ)) *
            pd γ (pd α φ) (poincarePoint g z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · rw [hηΛ α α]
    · intro γ _ hγα
      rw [hηΛ α γ, minkowskiMat_offdiag (Ne.symm hγα), zero_mul]
    · intro hα
      exact absurd (Finset.mem_univ α) hα
  rw [hbox, hkg.2 (poincarePoint g z)]
  rfl

theorem canonicalScalarStressEnergy_pullback
    (g : PoincareGroup) (M : ℝ) (φ : MinkowskiSpace → ℝ) :
    canonicalScalarStressEnergy M (pullbackScalar g φ) =
      pullbackTensor g (canonicalScalarStressEnergy M φ) := by
  ext z a b
  have hηΛ (α β : Fin 4) :
      (∑ c : Fin 4, ∑ d : Fin 4, minkowskiMat c d * (g.2.val α c * g.2.val β d)) =
        minkowskiMat α β := by
    have h := congrFun (congrFun (lorentz_mul_minkowskiMat_transpose g.2) α) β
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [← h]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hkin : scalarKinetic (fun _ => minkowskiMat) (pullbackScalar g φ) z =
      scalarKinetic (fun _ => minkowskiMat) φ (poincarePoint g z) := by
    have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat := minkowskiMat_inv_four
    unfold scalarKinetic
    simp only [hinv, pd_pullbackScalar]
    congr 1
    calc ∑ c : Fin 4, ∑ d : Fin 4, minkowskiMat c d *
            ((∑ α : Fin 4, g.2.val α c * pd α φ (poincarePoint g z)) *
              (∑ β : Fin 4, g.2.val β d * pd β φ (poincarePoint g z)))
        = ∑ c : Fin 4, ∑ d : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            minkowskiMat c d * (g.2.val α c * g.2.val β d) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => by ring
      _ = ∑ c : Fin 4, ∑ α : Fin 4, ∑ d : Fin 4, ∑ β : Fin 4,
            minkowskiMat c d * (g.2.val α c * g.2.val β d) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ β : Fin 4,
            minkowskiMat c d * (g.2.val α c * g.2.val β d) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) :=
          Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ c : Fin 4, ∑ β : Fin 4, ∑ d : Fin 4,
            minkowskiMat c d * (g.2.val α c * g.2.val β d) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            minkowskiMat c d * (g.2.val α c * g.2.val β d) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            (∑ c : Fin 4, ∑ d : Fin 4, minkowskiMat c d * (g.2.val α c * g.2.val β d)) *
              (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          simp only [Finset.sum_mul]
      _ = ∑ α : Fin 4, ∑ β : Fin 4,
            minkowskiMat α β * (pd α φ (poincarePoint g z) * pd β φ (poincarePoint g z)) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hηΛ α β]
  set p := poincarePoint g z
  set L : ℝ := scalarKinetic (fun _ => minkowskiMat) φ p + canonicalScalarPotential M (φ p)
  set dφ : Fin 4 → ℝ := fun α => pd α φ p
  have hηT : (∑ β : Fin 4, ∑ α : Fin 4, g.2.val α a * minkowskiMat α β * g.2.val β b) =
      minkowskiMat a b := by
    have h := congrFun (congrFun (lorentz_transpose_mul_minkowskiMat g.2) a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] using h
  have hLHS : canonicalScalarStressEnergy M (pullbackScalar g φ) z a b =
      (∑ α : Fin 4, g.2.val α a * dφ α) * (∑ β : Fin 4, g.2.val β b * dφ β) -
        minkowskiMat a b * L := by
    change pd a (pullbackScalar g φ) z * pd b (pullbackScalar g φ) z -
        minkowskiMat a b * (scalarKinetic (fun _ => minkowskiMat) (pullbackScalar g φ) z +
          canonicalScalarPotential M (pullbackScalar g φ z)) = _
    rw [hkin, pd_pullbackScalar, pd_pullbackScalar]
    rfl
  have hRHS : pullbackTensor g (canonicalScalarStressEnergy M φ) z a b =
      ∑ β : Fin 4, ∑ α : Fin 4,
        g.2.val α a * (dφ α * dφ β - minkowskiMat α β * L) * g.2.val β b := by
    simp only [pullbackTensor, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rfl
  rw [hLHS, hRHS, ← hηT]
  have h1 : (∑ α : Fin 4, g.2.val α a * dφ α) * (∑ β : Fin 4, g.2.val β b * dφ β) =
      ∑ β : Fin 4, ∑ α : Fin 4, g.2.val α a * (dφ α * dφ β) * g.2.val β b := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  have h2 : (∑ β : Fin 4, ∑ α : Fin 4, g.2.val α a * minkowskiMat α β * g.2.val β b) * L =
      ∑ β : Fin 4, ∑ α : Fin 4, g.2.val α a * (minkowskiMat α β * L) * g.2.val β b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

theorem poincareWedgeEnergy_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincareWedgeEnergy g T s = nullRayWedgeEnergy (pullbackTensor g T) s := by
  unfold poincareWedgeEnergy nullRayWedgeEnergy
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_pi_apply 0))
    fun x _ => ?_
  rw [← quad_pullbackTensor, quad_stdTimeVec_stdTimeVec]

theorem poincareWedgeEnergyFlux_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincareWedgeEnergyFlux g T s = nullRayWedgeEnergyFlux (pullbackTensor g T) s := by
  unfold poincareWedgeEnergyFlux nullRayWedgeEnergyFlux poincareGroupNullDir
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_pi_apply 0))
    fun x _ => ?_
  rw [← quad_pullbackTensor]

theorem poincarePlaneEnergyIntegral_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincarePlaneEnergyIntegral g T s = nullRayPlaneEnergyIntegral (pullbackTensor g T) s := by
  unfold poincarePlaneEnergyIntegral nullRayPlaneEnergyIntegral poincareGroupEdgeParam
    poincareGroupNullDir
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← quad_pullbackTensor]

theorem poincareWedgeEnergy_canonicalScalar_eq_pullback
    (g : PoincareGroup) (M : ℝ) (φ : MinkowskiSpace → ℝ) (s : ℝ) :
    poincareWedgeEnergy g (canonicalScalarStressEnergy M φ) s =
      nullRayWedgeEnergy (canonicalScalarStressEnergy M (pullbackScalar g φ)) s := by
  rw [poincareWedgeEnergy_eq_pullback, canonicalScalarStressEnergy_pullback]

end StructuralProperties

section StandardWedgeDerivatives

private theorem integrable_one_add_abs_rpow_neg_four_thirds :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-(4 / 3 : ℝ))) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-(4 / 3 : ℝ))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hpre_pos : (fun t : ℝ => t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp
  have hpos_shift : IntegrableOn (fun t : ℝ => (t + 1) ^ (-(4 / 3 : ℝ))) (Ioi (0 : ℝ)) := by
    rw [← hpre_pos]
    exact ((measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).integrableOn_comp_preimage
      (measurableEmbedding_addRight (1 : ℝ))).mpr h1
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(4 / 3 : ℝ))) (Ioi (0 : ℝ)) := by
    refine hpos_shift.congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [abs_of_pos ht, add_comm]
  have hpre_neg : (fun t : ℝ => -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext t; simp
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(4 / 3 : ℝ))) (Iio (0 : ℝ)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg).mpr hpos
    rw [hpre_neg] at h
    refine h.congr_fun (fun t _ => ?_) measurableSet_Iio
    simp only [Function.comp_apply, abs_neg]
  have hunion : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-(4 / 3 : ℝ))) (Iio 0 ∪ Ioi 0) :=
    hneg.union hpos
  have hae : (Set.univ : Set ℝ) =ᵐ[volume] (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) := by
    have h1 : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      refine MeasureTheory.ae_eq_univ.mpr ?_
      have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = {(0 : ℝ)} := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
      rw [hcompl]
      exact Real.volume_singleton
    exact h1.symm
  exact integrableOn_univ.mp (hunion.congr_set_ae hae)

private theorem integrable_inv_one_add_norm_pow_four_fin3 :
    Integrable (fun x : Fin 3 → ℝ => ((1 + ‖x‖) ^ 4)⁻¹) := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ (-(4 / 3 : ℝ))
  have hg : Integrable g := integrable_one_add_abs_rpow_neg_four_thirds
  have hg1 : Integrable (fun z : Fin 1 → ℝ => g (z 0)) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable hg
  have hg2 : Integrable (fun y : Fin 2 → ℝ => g (y 0) * g (y 1)) := by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin 1 → ℝ) => g p.1 * g (p.2 0)) volume := by
      rw [Measure.volume_eq_prod]
      exact hg.mul_prod hg1
    exact (hmp.integrable_comp_of_integrable hprod).congr (ae_of_all _ fun y => rfl)
  have hg3 : Integrable (fun x : Fin 3 → ℝ => g (x 0) * (g (x 1) * g (x 2))) := by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have hprod :
        Integrable (fun p : ℝ × (Fin 2 → ℝ) => g p.1 * (g (p.2 0) * g (p.2 1))) volume := by
      rw [Measure.volume_eq_prod]
      exact hg.mul_prod hg2
    exact (hmp.integrable_comp_of_integrable hprod).congr (ae_of_all _ fun x => rfl)
  have hcont : Continuous (fun x : Fin 3 → ℝ => ((1 + ‖x‖) ^ 4)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add continuous_norm).pow 4) fun x => ?_
    exact (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) 4).ne'
  refine hg3.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hxpos : (0 : ℝ) < 1 + ‖x‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hxpos.le 4))]
  have hi (i : Fin 3) : (1 + ‖x‖) ^ (-(4 / 3 : ℝ)) ≤ g (x i) := by
    have hxi_pos : (0 : ℝ) < 1 + |x i| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (x i))
    refine Real.rpow_le_rpow_of_nonpos hxi_pos ?_ (by norm_num)
    have hle : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith
  have hrpos : (0 : ℝ) ≤ (1 + ‖x‖) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hxpos.le _
  have hgi_nn (i : Fin 3) : (0 : ℝ) ≤ g (x i) :=
    Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg (x i))).le _
  have hmul :
      (1 + ‖x‖) ^ (-(4 / 3 : ℝ)) *
        ((1 + ‖x‖) ^ (-(4 / 3 : ℝ)) * (1 + ‖x‖) ^ (-(4 / 3 : ℝ))) ≤
      g (x 0) * (g (x 1) * g (x 2)) :=
    mul_le_mul (hi 0) (mul_le_mul (hi 1) (hi 2) hrpos (hgi_nn 1))
      (mul_nonneg hrpos hrpos) (hgi_nn 0)
  have heq :
      ((1 + ‖x‖) ^ 4)⁻¹ =
        (1 + ‖x‖) ^ (-(4 / 3 : ℝ)) *
          ((1 + ‖x‖) ^ (-(4 / 3 : ℝ)) * (1 + ‖x‖) ^ (-(4 / 3 : ℝ))) := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    have h4 : -(4 / 3 : ℝ) + (-(4 / 3 : ℝ) + -(4 / 3 : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_neg hxpos.le, Real.rpow_natCast]
  rw [heq]
  exact hmul

private theorem integrable_inv_one_add_norm_pow_five_fin3 :
    Integrable (fun x : Fin 3 → ℝ => ((1 + ‖x‖) ^ 5)⁻¹) := by
  have hcont : Continuous (fun x : Fin 3 → ℝ => ((1 + ‖x‖) ^ 5)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add continuous_norm).pow 5) fun x => ?_
    exact (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) 5).ne'
  refine integrable_inv_one_add_norm_pow_four_fin3.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hxpos : (0 : ℝ) < 1 + ‖x‖ := lt_of_lt_of_le zero_lt_one h1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hxpos.le 5))]
  exact inv_anti₀ (pow_pos hxpos 4) (pow_le_pow_right₀ h1 (by decide : 4 ≤ 5))

private theorem integrable_inv_one_add_norm_pow_five_fin2 :
    Integrable (fun y : Fin 2 → ℝ => ((1 + ‖y‖) ^ 5)⁻¹) := by
  let g : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq
  have hg1 : Integrable (fun z : Fin 1 → ℝ => g (z 0)) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable hg
  have hg2 : Integrable (fun y : Fin 2 → ℝ => g (y 0) * g (y 1)) := by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin 1 → ℝ) => g p.1 * g (p.2 0)) volume := by
      rw [Measure.volume_eq_prod]
      exact hg.mul_prod hg1
    exact (hmp.integrable_comp_of_integrable hprod).congr (ae_of_all _ fun y => rfl)
  have hcont : Continuous (fun y : Fin 2 → ℝ => ((1 + ‖y‖) ^ 5)⁻¹) := by
    refine Continuous.inv₀ ((continuous_const.add continuous_norm).pow 5) fun y => ?_
    exact (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)) 5).ne'
  refine hg2.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hypos : (0 : ℝ) < 1 + ‖y‖ := lt_of_lt_of_le zero_lt_one h1
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hypos.le 5))]
  have hsq (i : Fin 2) : 1 + y i ^ 2 ≤ (1 + ‖y‖) ^ 2 := by
    have hle : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
    have hy2 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    nlinarith [norm_nonneg y]
  have hprod : (1 + y 0 ^ 2) * (1 + y 1 ^ 2) ≤ (1 + ‖y‖) ^ 5 := by
    have h4 : (1 + y 0 ^ 2) * (1 + y 1 ^ 2) ≤ (1 + ‖y‖) ^ 2 * (1 + ‖y‖) ^ 2 :=
      mul_le_mul (hsq 0) (hsq 1) (by positivity) (pow_nonneg hypos.le 2)
    have h45 : (1 + ‖y‖) ^ 4 ≤ (1 + ‖y‖) ^ 5 := pow_le_pow_right₀ h1 (by decide : 4 ≤ 5)
    nlinarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 + y 0 ^ 2) * (1 + y 1 ^ 2)) hprod
  simpa only [g, mul_inv] using hinv

private theorem slicePoint_shift_eq (s : ℝ) (z : Fin 3 → ℝ) :
    slicePoint s (z + Pi.single 0 s) = slicePoint 0 z + s • stdNullVec := by
  ext i
  fin_cases i
  · change s = 0 + s * 1; ring
  · change (z + (Pi.single 0 s : Fin 3 → ℝ)) 0 = z 0 + s * 1; simp
  · change (z + (Pi.single 0 s : Fin 3 → ℝ)) 1 = z 1 + s * 0; simp
  · change (z + (Pi.single 0 s : Fin 3 → ℝ)) 2 = z 2 + s * 0; simp

private theorem norm_shift_comparison {R s : ℝ} (hs : |s| ≤ R) (z : Fin 3 → ℝ) :
    1 + ‖z‖ ≤ (1 + R) * (1 + ‖z + Pi.single 0 s‖) := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  have htri : ‖z‖ ≤ ‖z + Pi.single 0 s‖ + ‖(Pi.single 0 s : Fin 3 → ℝ)‖ := by
    have h := norm_sub_le (z + Pi.single 0 s) (Pi.single 0 s)
    simpa only [add_sub_cancel_right] using h
  have hsingle : ‖(Pi.single 0 s : Fin 3 → ℝ)‖ ≤ R := by
    rw [pi_norm_le_iff_of_nonneg hR]
    intro i
    by_cases hi : i = 0
    · subst hi; simpa [Real.norm_eq_abs] using hs
    · simp [Pi.single_eq_of_ne hi, hR]
  nlinarith [norm_nonneg (z + Pi.single 0 s)]

private theorem setIntegral_wedgeHalfSpace_shift (s : ℝ) (F : (Fin 3 → ℝ) → ℝ) :
    ∫ x in wedgeHalfSpace s, F x =
      ∫ z in wedgeHalfSpace 0, F (z + Pi.single 0 s) := by
  have hpre : (fun z : Fin 3 → ℝ => z + Pi.single 0 s) ⁻¹' wedgeHalfSpace s = wedgeHalfSpace 0 := by
    ext z
    simp [wedgeHalfSpace]
  have hmp : MeasurePreserving (fun z : Fin 3 → ℝ => z + Pi.single 0 s) volume volume :=
    measurePreserving_add_right (volume : Measure (Fin 3 → ℝ)) (Pi.single 0 s : Fin 3 → ℝ)
  rw [← hpre]
  exact (hmp.setIntegral_preimage_emb
    (measurableEmbedding_addRight (Pi.single 0 s : Fin 3 → ℝ)) F (wedgeHalfSpace s)).symm

private theorem hasDerivAt_along_stdNullVec {f : MinkowskiSpace → ℝ}
    (hf : ContDiff ℝ 1 f) (x₀ : MinkowskiSpace) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => f (x₀ + τ • stdNullVec))
      (pd 0 f (x₀ + s • stdNullVec) + pd 1 f (x₀ + s • stdNullVec)) s := by
  have hline : HasDerivAt (fun τ : ℝ => x₀ + τ • stdNullVec) stdNullVec s :=
    hasDerivAt_pi.mpr fun i => by
      simpa only [one_mul, zero_add, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_const s (x₀ i)).fun_add ((hasDerivAt_id s).mul_const (stdNullVec i))
  have hfd : HasFDerivAt f (fderiv ℝ f (x₀ + s • stdNullVec)) (x₀ + s • stdNullVec) :=
    (hf.differentiable one_ne_zero (x₀ + s • stdNullVec)).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt s hline
  have hvec : stdNullVec = Pi.single (0 : Fin 4) (1 : ℝ) + Pi.single (1 : Fin 4) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [stdNullVec]
  have hderiv : fderiv ℝ f (x₀ + s • stdNullVec) stdNullVec =
      pd 0 f (x₀ + s • stdNullVec) + pd 1 f (x₀ + s • stdNullVec) := by
    rw [hvec, map_add, pd, pd]
  rw [← hderiv]
  exact hcomp

private theorem continuous_slice_entry {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hC1 : ∀ a b : Fin 4, ContDiff ℝ 1 (fun x => T x a b)) (s : ℝ) (a b : Fin 4) :
    Continuous (fun z : Fin 3 → ℝ => T (slicePoint s (z + Pi.single 0 s)) a b) := by
  have hsp : Continuous (fun z : Fin 3 → ℝ => slicePoint s (z + Pi.single 0 s)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const
    · exact (continuous_apply 2).add continuous_const
  exact (hC1 a b).continuous.comp hsp

private theorem continuous_slice_pd {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hC1 : ∀ a b : Fin 4, ContDiff ℝ 1 (fun x => T x a b)) (s : ℝ) (a b c : Fin 4) :
    Continuous
      (fun z : Fin 3 → ℝ => pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s))) := by
  have hsp : Continuous (fun z : Fin 3 → ℝ => slicePoint s (z + Pi.single 0 s)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (continuous_apply 0).add continuous_const
    · exact (continuous_apply 1).add continuous_const
    · exact (continuous_apply 2).add continuous_const
  have hpd_cont : Continuous (fun x : MinkowskiSpace => pd c (fun y => T y a b) x) := by
    change Continuous ((ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))) ∘
      fderiv ℝ (fun y => T y a b))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single c (1 : ℝ))).continuous.comp
      ((hC1 a b).continuous_fderiv one_ne_zero)
  exact hpd_cont.comp hsp

private theorem slice_decay_shifted_bound
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : HasLocallyUniformTensorSliceDecay T) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ}, |s| ≤ R → ∀ (z : Fin 3 → ℝ) (a b c : Fin 4),
      |T (slicePoint s (z + Pi.single 0 s)) a b| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ ∧
      |pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s))| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := hdec.2 R hR
  have h1R : (0 : ℝ) ≤ (1 + R) ^ 5 := pow_nonneg (by linarith) 5
  refine ⟨C * (1 + R) ^ 5, mul_nonneg hC h1R, fun {s} hs z a b c => ?_⟩
  have hcomp := norm_shift_comparison hs z
  have hz1 : (0 : ℝ) < 1 + ‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
  have hpow : (1 + ‖z‖) ^ 5 ≤ (1 + R) ^ 5 * (1 + ‖z + Pi.single 0 s‖) ^ 5 := by
    have h := pow_le_pow_left₀ hz1.le hcomp 5
    simpa only [mul_pow] using h
  have hpt := hb s hs (z + Pi.single 0 s) a b c
  have hposz : (0 : ℝ) < (1 + ‖z‖) ^ 5 := pow_pos hz1 5
  constructor
  · rw [mul_comm (C * (1 + R) ^ 5), ← div_eq_inv_mul, le_div_iff₀ hposz]
    calc |T (slicePoint s (z + Pi.single 0 s)) a b| * (1 + ‖z‖) ^ 5
        ≤ |T (slicePoint s (z + Pi.single 0 s)) a b| *
            ((1 + R) ^ 5 * (1 + ‖z + Pi.single 0 s‖) ^ 5) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = (1 + R) ^ 5 * ((1 + ‖z + Pi.single 0 s‖) ^ 5 *
            |T (slicePoint s (z + Pi.single 0 s)) a b|) := by ring
      _ ≤ (1 + R) ^ 5 * C := mul_le_mul_of_nonneg_left hpt.1 h1R
      _ = C * (1 + R) ^ 5 := by ring
  · set v : ℝ := pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s))
    have hv : (1 + ‖z + Pi.single 0 s‖) ^ 5 * |v| ≤ C := hpt.2
    rw [mul_comm (C * (1 + R) ^ 5), ← div_eq_inv_mul, le_div_iff₀ hposz]
    calc |v| * (1 + ‖z‖) ^ 5
        ≤ |v| * ((1 + R) ^ 5 * (1 + ‖z + Pi.single 0 s‖) ^ 5) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg v)
      _ = (1 + R) ^ 5 * ((1 + ‖z + Pi.single 0 s‖) ^ 5 * |v|) := by ring
      _ ≤ (1 + R) ^ 5 * C := mul_le_mul_of_nonneg_left hv h1R
      _ = C * (1 + R) ^ 5 := by ring

private theorem integrableOn_wedge_entry
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : HasLocallyUniformTensorSliceDecay T) (s : ℝ) (a b : Fin 4) :
    IntegrableOn (fun z : Fin 3 → ℝ => T (slicePoint s (z + Pi.single 0 s)) a b)
      (wedgeHalfSpace 0) := by
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec (abs_nonneg s)
  refine (integrable_inv_one_add_norm_pow_five_fin3.const_mul K).integrableOn.mono'
    (continuous_slice_entry hdec.1 s a b).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hK le_rfl z a b 0).1

private theorem integrableOn_wedge_pd
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : HasLocallyUniformTensorSliceDecay T) (s : ℝ) (a b c : Fin 4) :
    IntegrableOn (fun z : Fin 3 → ℝ => pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s)))
      (wedgeHalfSpace 0) := by
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec (abs_nonneg s)
  refine (integrable_inv_one_add_norm_pow_five_fin3.const_mul K).integrableOn.mono'
    (continuous_slice_pd hdec.1 s a b c).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hK le_rfl z a b c).2

private theorem integrableOn_wedge_weight_entry
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : HasLocallyUniformTensorSliceDecay T) (s : ℝ) (a b : Fin 4) :
    IntegrableOn (fun z : Fin 3 → ℝ => z 0 * T (slicePoint s (z + Pi.single 0 s)) a b)
      (wedgeHalfSpace 0) := by
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec (abs_nonneg s)
  have hcont : Continuous (fun z : Fin 3 → ℝ => z 0 * T (slicePoint s (z + Pi.single 0 s)) a b) :=
    (continuous_apply 0).mul (continuous_slice_entry hdec.1 s a b)
  refine (integrable_inv_one_add_norm_pow_four_fin3.const_mul K).integrableOn.mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hz1 : (0 : ℝ) < 1 + ‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
  have hz0 : |z 0| ≤ 1 + ‖z‖ := by
    have h := norm_le_pi_norm z 0
    rw [Real.norm_eq_abs] at h
    linarith
  have hb := (hK le_rfl z a b 0).1
  calc |z 0| * |T (slicePoint s (z + Pi.single 0 s)) a b|
      ≤ (1 + ‖z‖) * (K * ((1 + ‖z‖) ^ 5)⁻¹) :=
        mul_le_mul hz0 hb (abs_nonneg _) hz1.le
    _ = K * ((1 + ‖z‖) ^ 4)⁻¹ := by
        have hpos : (1 + ‖z‖) ≠ 0 := hz1.ne'
        field_simp [hpos]

private theorem integrableOn_wedge_weight_pd
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : HasLocallyUniformTensorSliceDecay T) (s : ℝ) (a b c : Fin 4) :
    IntegrableOn
      (fun z : Fin 3 → ℝ => z 0 * pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s)))
      (wedgeHalfSpace 0) := by
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec (abs_nonneg s)
  have hcont : Continuous
      (fun z : Fin 3 → ℝ => z 0 * pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s))) :=
    (continuous_apply 0).mul (continuous_slice_pd hdec.1 s a b c)
  refine (integrable_inv_one_add_norm_pow_four_fin3.const_mul K).integrableOn.mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hz1 : (0 : ℝ) < 1 + ‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
  have hz0 : |z 0| ≤ 1 + ‖z‖ := by
    have h := norm_le_pi_norm z 0
    rw [Real.norm_eq_abs] at h
    linarith
  set v : ℝ := pd c (fun y => T y a b) (slicePoint s (z + Pi.single 0 s))
  have hb : |v| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK le_rfl z a b c).2
  calc |z 0| * |v|
      ≤ (1 + ‖z‖) * (K * ((1 + ‖z‖) ^ 5)⁻¹) :=
        mul_le_mul hz0 hb (abs_nonneg v) hz1.le
    _ = K * ((1 + ‖z‖) ^ 4)⁻¹ := by
        have hpos : (1 + ‖z‖) ≠ 0 := hz1.ne'
        field_simp [hpos]

private theorem fderiv_slice_comp (f : MinkowskiSpace → ℝ) (hf : ContDiff ℝ 1 f)
    (s : ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (fun w : Fin 3 → ℝ => f (slicePoint s (w + Pi.single 0 s))) z (Pi.single i 1) =
      pd i.succ f (slicePoint s (z + Pi.single 0 s)) := by
  let L : (Fin 3 → ℝ) →L[ℝ] MinkowskiSpace :=
    ContinuousLinearMap.pi fun a : Fin 4 =>
      Fin.cases (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (fun k => ContinuousLinearMap.proj k) a
  have hmap (w : Fin 3 → ℝ) :
      slicePoint s (w + Pi.single 0 s) = slicePoint s (Pi.single 0 s) + L w := by
    ext a
    fin_cases a
    · change s = s + 0; ring
    · change (w + (Pi.single 0 s : Fin 3 → ℝ)) 0 = (Pi.single 0 s : Fin 3 → ℝ) 0 + w 0
      simp [add_comm]
    · change (w + (Pi.single 0 s : Fin 3 → ℝ)) 1 = (Pi.single 0 s : Fin 3 → ℝ) 1 + w 1
      simp
    · change (w + (Pi.single 0 s : Fin 3 → ℝ)) 2 = (Pi.single 0 s : Fin 3 → ℝ) 2 + w 2
      simp
  have hfd_map : HasFDerivAt (fun w : Fin 3 → ℝ => slicePoint s (w + Pi.single 0 s)) L z := by
    have hfun : (fun w : Fin 3 → ℝ => slicePoint s (w + Pi.single 0 s)) =
        fun w => slicePoint s (Pi.single 0 s) + L w := funext hmap
    rw [hfun]
    simpa only [zero_add] using
      (hasFDerivAt_const (slicePoint s (Pi.single 0 s)) z).fun_add L.hasFDerivAt
  have hcomp := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp z hfd_map
  have hLi : L (Pi.single i (1 : ℝ)) = Pi.single i.succ (1 : ℝ) := by
    ext a
    refine Fin.cases ?_ (fun k => ?_) a
    · change (0 : ℝ) = (Pi.single i.succ (1 : ℝ) : MinkowskiSpace) 0
      simp
    · change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k =
          (Pi.single i.succ (1 : ℝ) : MinkowskiSpace) k.succ
      simp [Pi.single_apply, Fin.succ_inj]
  change (fderiv ℝ (f ∘ fun w : Fin 3 → ℝ => slicePoint s (w + Pi.single 0 s)) z)
      (Pi.single i 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hLi, pd]

private theorem hasDerivAt_insertNth {F : (Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (k : Fin 3) (r : Fin 2 → ℝ) (w : ℝ) :
    HasDerivAt (fun τ : ℝ => F (k.insertNth τ r))
      (fderiv ℝ F (k.insertNth w r) (Pi.single k 1)) w := by
  have hins : ∀ τ : ℝ,
      k.insertNth τ r = k.insertNth 0 r + τ • (Pi.single k (1 : ℝ) : Fin 3 → ℝ) := by
    intro τ
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove]
  have hline : HasDerivAt (fun τ : ℝ => k.insertNth τ r) (Pi.single k (1 : ℝ) : Fin 3 → ℝ) w := by
    let x0 : Fin 3 → ℝ := k.insertNth 0 r
    let v : Fin 3 → ℝ := Pi.single k (1 : ℝ)
    have hfun : (fun τ : ℝ => (k.insertNth τ r : Fin 3 → ℝ)) = fun τ => x0 + τ • v :=
      funext hins
    rw [hfun]
    exact hasDerivAt_pi.mpr fun j => by
      simpa only [one_mul, zero_add, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_const w (x0 j)).fun_add ((hasDerivAt_id w).mul_const (v j))
  exact ((hF.differentiable one_ne_zero (k.insertNth w r)).hasFDerivAt).comp_hasDerivAt w hline

private theorem integral_pd_transverse_eq_zero (j : Fin 2) {F : (Fin 3 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hF_int : IntegrableOn F (wedgeHalfSpace 0))
    (hDF_int : IntegrableOn (fun z : Fin 3 → ℝ => fderiv ℝ F z (Pi.single j.succ 1))
      (wedgeHalfSpace 0)) :
    ∫ z in wedgeHalfSpace 0, fderiv ℝ F z (Pi.single j.succ 1) = 0 := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j.succ
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j.succ
  let S2 : Set (Fin 2 → ℝ) := {r | 0 < r 0}
  have hpre : e ⁻¹' ((Set.univ : Set ℝ) ×ˢ S2) = wedgeHalfSpace 0 := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, S2, wedgeHalfSpace,
      Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_apply]
    change 0 < j.succ.removeNth z 0 ↔ 0 < z 0
    have h0 : j.succ.succAbove 0 = 0 := by
      fin_cases j <;> decide
    simp [Fin.removeNth, h0]
  have hF_prod : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p))
      ((Set.univ : Set ℝ) ×ˢ S2) := by
    rw [← hpre] at hF_int
    have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (s := (Set.univ : Set ℝ) ×ˢ S2) (f := fun p => F (e.symm p))).mp
    exact h (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hF_int)
  have hDF_prod : IntegrableOn
      (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (e.symm p) (Pi.single j.succ 1))
      ((Set.univ : Set ℝ) ×ˢ S2) := by
    rw [← hpre] at hDF_int
    have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (s := (Set.univ : Set ℝ) ×ˢ S2)
      (f := fun p => fderiv ℝ F (e.symm p) (Pi.single j.succ 1))).mp
    exact h (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hDF_int)
  have heq : ∫ z in wedgeHalfSpace 0, fderiv ℝ F z (Pi.single j.succ 1) =
      ∫ p in (Set.univ : Set ℝ) ×ˢ S2, fderiv ℝ F (e.symm p) (Pi.single j.succ 1) := by
    rw [← hpre]
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p => fderiv ℝ F (e.symm p) (Pi.single j.succ 1)) ((Set.univ : Set ℝ) ×ˢ S2)
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  rw [heq]
  have hprod_meas : (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict ((Set.univ : Set ℝ) ×ˢ S2) =
      (volume : Measure ℝ).prod ((volume : Measure (Fin 2 → ℝ)).restrict S2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hF_ae : ∀ᵐ r ∂((volume : Measure (Fin 2 → ℝ)).restrict S2),
      Integrable (fun w : ℝ => F (e.symm (w, r))) volume := by
    have h1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p))
        ((volume : Measure ℝ).prod ((volume : Measure (Fin 2 → ℝ)).restrict S2)) := by
      rw [← hprod_meas]; exact hF_prod
    exact h1.swap.prod_right_ae
  have hDF_prod' : Integrable
      (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (e.symm p) (Pi.single j.succ 1))
      ((volume : Measure ℝ).prod ((volume : Measure (Fin 2 → ℝ)).restrict S2)) := by
    rw [← hprod_meas]; exact hDF_prod
  have hDF_ae : ∀ᵐ r ∂((volume : Measure (Fin 2 → ℝ)).restrict S2),
      Integrable (fun w : ℝ => fderiv ℝ F (e.symm (w, r)) (Pi.single j.succ 1)) volume :=
    hDF_prod'.swap.prod_right_ae
  have hswap : ∫ p in (Set.univ : Set ℝ) ×ˢ S2, fderiv ℝ F (e.symm p) (Pi.single j.succ 1) =
      ∫ r in S2, ∫ w : ℝ, fderiv ℝ F (e.symm (w, r)) (Pi.single j.succ 1) := by
    rw [hprod_meas]
    exact integral_prod_symm _ hDF_prod'
  rw [hswap]
  have hzero : ∀ᵐ r ∂((volume : Measure (Fin 2 → ℝ)).restrict S2),
      (∫ w : ℝ, fderiv ℝ F (e.symm (w, r)) (Pi.single j.succ 1)) = 0 := by
    filter_upwards [hF_ae, hDF_ae] with r hFr hDFr
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun w => hasDerivAt_insertNth hF j.succ r w) hDFr hFr
  rw [integral_congr_ae hzero, integral_zero]

private theorem integral_wedgeHalfSpace_pd0_eq {F : (Fin 3 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hF_int : IntegrableOn F (wedgeHalfSpace 0))
    (hDF_int : IntegrableOn (fun z : Fin 3 → ℝ => fderiv ℝ F z (Pi.single 0 1))
      (wedgeHalfSpace 0)) :
    ∫ z in wedgeHalfSpace 0, fderiv ℝ F z (Pi.single 0 1) =
      -(∫ y : Fin 2 → ℝ, F (Fin.cons 0 y)) := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hpre : e ⁻¹' (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ))) = wedgeHalfSpace 0 := by
    ext z
    simp [e, wedgeHalfSpace]
  have hsymm_eq (u : ℝ) (y : Fin 2 → ℝ) : e.symm (u, y) = Fin.cons u y := by
    ext i
    fin_cases i <;> rfl
  have hF_prod : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p))
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := by
    rw [← hpre] at hF_int
    have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (s := Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ))) (f := fun p => F (e.symm p))).mp
    exact h (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hF_int)
  have hDF_prod : IntegrableOn
      (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (e.symm p) (Pi.single 0 1))
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ))) := by
    rw [← hpre] at hDF_int
    have h := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (s := Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ)))
      (f := fun p => fderiv ℝ F (e.symm p) (Pi.single 0 1))).mp
    exact h (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hDF_int)
  have heq : ∫ z in wedgeHalfSpace 0, fderiv ℝ F z (Pi.single 0 1) =
      ∫ p in Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ)),
        fderiv ℝ F (e.symm p) (Pi.single 0 1) := by
    rw [← hpre]
    have h := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p => fderiv ℝ F (e.symm p) (Pi.single 0 1))
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ)))
    simpa only [MeasurableEquiv.symm_apply_apply] using h
  rw [heq]
  have hprod_meas :
      (volume : Measure (ℝ × (Fin 2 → ℝ))).restrict
        (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ))) =
      ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hF_ae : ∀ᵐ y : Fin 2 → ℝ, IntegrableOn (fun u : ℝ => F (e.symm (u, y))) (Ioi (0 : ℝ)) := by
    have h1 : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e.symm p))
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ))) := by
      rw [← hprod_meas]; exact hF_prod
    exact h1.swap.prod_right_ae
  have hDF_prod' : Integrable
      (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ F (e.symm p) (Pi.single 0 1))
      (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure (Fin 2 → ℝ))) := by
    rw [← hprod_meas]; exact hDF_prod
  have hDF_ae : ∀ᵐ y : Fin 2 → ℝ,
      IntegrableOn (fun u : ℝ => fderiv ℝ F (e.symm (u, y)) (Pi.single 0 1)) (Ioi (0 : ℝ)) :=
    hDF_prod'.swap.prod_right_ae
  have hswap : ∫ p in Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin 2 → ℝ)),
        fderiv ℝ F (e.symm p) (Pi.single 0 1) =
      ∫ y : Fin 2 → ℝ, ∫ u in Ioi (0 : ℝ), fderiv ℝ F (e.symm (u, y)) (Pi.single 0 1) := by
    rw [hprod_meas]
    exact integral_prod_symm _ hDF_prod'
  rw [hswap, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hF_ae, hDF_ae] with y hFy hDFy
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun τ : ℝ => F (e.symm (τ, y)))
        (fderiv ℝ F (e.symm (u, y)) (Pi.single 0 1)) u := fun u _ =>
    hasDerivAt_insertNth hF 0 y u
  have htend : Tendsto (fun u : ℝ => F (e.symm (u, y))) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun u hu => hderiv u hu.out.le) hDFy hFy
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hDFy htend
  rw [hftc, zero_sub, hsymm_eq 0 y]

private theorem nullRayWedgeEnergy_deriv_eval
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    2 * Real.pi * ∫ z in wedgeHalfSpace 0,
      z 0 * (pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) =
      nullRayWedgeEnergyFlux T s := by
  let p (z : Fin 3 → ℝ) : MinkowskiSpace := slicePoint s (z + Pi.single 0 s)
  have hsym01 (y : MinkowskiSpace) : T y 1 0 = T y 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hsym y) 0) 1
  have hcons0 (z : Fin 3 → ℝ) :
      pd 0 (fun y => T y 0 0) (p z) =
        pd 1 (fun y => T y 1 0) (p z) +
        pd 2 (fun y => T y 2 0) (p z) +
        pd 3 (fun y => T y 3 0) (p z) := by
    have hc := hcons (p z) 0
    simp only [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply] at hc
    norm_num at hc
    linarith
  let G0 : (Fin 3 → ℝ) → ℝ := fun z => z 0 * (T (p z) 0 0 + T (p z) 1 0)
  let G2 : (Fin 3 → ℝ) → ℝ := fun z => z 0 * T (p z) 2 0
  let G3 : (Fin 3 → ℝ) → ℝ := fun z => z 0 * T (p z) 3 0
  have hsp_smooth : ContDiff ℝ 1 p := by
    refine contDiff_pi.mpr fun a => ?_
    fin_cases a
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (0 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
    · exact (ContinuousLinearMap.proj (1 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
    · exact (ContinuousLinearMap.proj (2 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
  have hG0_C1 : ContDiff ℝ 1 G0 :=
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.mul
      (((hdec.1 0 0).comp hsp_smooth).add ((hdec.1 1 0).comp hsp_smooth))
  have hG2_C1 : ContDiff ℝ 1 G2 :=
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.mul
      ((hdec.1 2 0).comp hsp_smooth)
  have hG3_C1 : ContDiff ℝ 1 G3 :=
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.mul
      ((hdec.1 3 0).comp hsp_smooth)
  have hDG0 (z : Fin 3 → ℝ) :
      fderiv ℝ G0 z (Pi.single 0 1) =
        (T (p z) 0 0 + T (p z) 1 0) +
          z 0 * (pd 1 (fun y => T y 0 0) (p z) + pd 1 (fun y => T y 1 0) (p z)) := by
    have h1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
    have h2a : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) 0 0) z :=
      ((hdec.1 0 0).comp hsp_smooth).differentiable one_ne_zero z
    have h2b : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) 1 0) z :=
      ((hdec.1 1 0).comp hsp_smooth).differentiable one_ne_zero z
    have hmul : fderiv ℝ G0 z =
        z 0 • (fderiv ℝ (fun w : Fin 3 → ℝ => T (p w) 0 0) z +
            fderiv ℝ (fun w : Fin 3 → ℝ => T (p w) 1 0) z) +
          (T (p z) 0 0 + T (p z) 1 0) • fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (h1.hasFDerivAt.mul (h2a.hasFDerivAt.add h2b.hasFDerivAt)).fderiv
    have heval_pt := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) hmul
    have hp0 : fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single 0 1) = 1 := by
      change fderiv ℝ (⇑(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) z
        (Pi.single 0 1) = 1
      rw [(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).fderiv]
      simp
    have hfa := fderiv_slice_comp (fun y => T y 0 0) (hdec.1 0 0) s z 0
    have hfb := fderiv_slice_comp (fun y => T y 1 0) (hdec.1 1 0) s z 0
    rw [heval_pt]
    change z 0 * (fderiv ℝ (fun w => T (p w) 0 0) z (Pi.single 0 1) +
        fderiv ℝ (fun w => T (p w) 1 0) z (Pi.single 0 1)) +
      (T (p z) 0 0 + T (p z) 1 0) * fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single 0 1) = _
    rw [hp0, hfa, hfb]
    change z 0 * (pd (1 : Fin 4) (fun y => T y 0 0) (p z) +
        pd (1 : Fin 4) (fun y => T y 1 0) (p z)) +
      (T (p z) 0 0 + T (p z) 1 0) * 1 = _
    ring
  have hDG2 (z : Fin 3 → ℝ) :
      fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1) = z 0 * pd 2 (fun y => T y 2 0) (p z) := by
    have h1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
    have h2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) 2 0) z :=
      ((hdec.1 2 0).comp hsp_smooth).differentiable one_ne_zero z
    have hmul : fderiv ℝ G2 z =
        z 0 • fderiv ℝ (fun w : Fin 3 → ℝ => T (p w) 2 0) z +
          T (p z) 2 0 • fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    have heval_pt := congrArg
      (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single (0 : Fin 2).succ 1)) hmul
    have hp0 : fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single (0 : Fin 2).succ 1) = 0 := by
      change fderiv ℝ (⇑(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) z
        (Pi.single (0 : Fin 2).succ 1) = 0
      rw [(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).fderiv]
      simp
    have hf2 := fderiv_slice_comp (fun y => T y 2 0) (hdec.1 2 0) s z 1
    rw [heval_pt]
    change z 0 * fderiv ℝ (fun w => T (p w) 2 0) z (Pi.single (0 : Fin 2).succ 1) +
      T (p z) 2 0 * fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single (0 : Fin 2).succ 1) = _
    rw [hp0, mul_zero, add_zero]
    exact congrArg (fun r => z 0 * r) hf2
  have hDG3 (z : Fin 3 → ℝ) :
      fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1) = z 0 * pd 3 (fun y => T y 3 0) (p z) := by
    have h1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt
    have h2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) 3 0) z :=
      ((hdec.1 3 0).comp hsp_smooth).differentiable one_ne_zero z
    have hmul : fderiv ℝ G3 z =
        z 0 • fderiv ℝ (fun w : Fin 3 → ℝ => T (p w) 3 0) z +
          T (p z) 3 0 • fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z :=
      (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    have heval_pt := congrArg
      (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single (1 : Fin 2).succ 1)) hmul
    have hp0 : fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single (1 : Fin 2).succ 1) = 0 := by
      change fderiv ℝ (⇑(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) z
        (Pi.single (1 : Fin 2).succ 1) = 0
      rw [(ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).fderiv]
      simp
    have hf3 := fderiv_slice_comp (fun y => T y 3 0) (hdec.1 3 0) s z 2
    rw [heval_pt]
    change z 0 * fderiv ℝ (fun w => T (p w) 3 0) z (Pi.single (1 : Fin 2).succ 1) +
      T (p z) 3 0 * fderiv ℝ (fun w : Fin 3 → ℝ => w 0) z (Pi.single (1 : Fin 2).succ 1) = _
    rw [hp0, mul_zero, add_zero]
    exact congrArg (fun r => z 0 * r) hf3
  have hG0_int : IntegrableOn G0 (wedgeHalfSpace 0) := by
    have hfun : G0 = fun z => z 0 * T (p z) 0 0 + z 0 * T (p z) 1 0 :=
      funext fun z => mul_add _ _ _
    rw [hfun]
    exact (integrableOn_wedge_weight_entry hdec s 0 0).add
      (integrableOn_wedge_weight_entry hdec s 1 0)
  have hDG0_int : IntegrableOn (fun z => fderiv ℝ G0 z (Pi.single 0 1)) (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ G0 z (Pi.single 0 1)) =
        fun z => (T (p z) 0 0 + T (p z) 1 0) +
          (z 0 * pd 1 (fun y => T y 0 0) (p z) + z 0 * pd 1 (fun y => T y 1 0) (p z)) :=
      funext fun z => by rw [hDG0 z, mul_add]
    rw [hfun]
    exact ((integrableOn_wedge_entry hdec s 0 0).add (integrableOn_wedge_entry hdec s 1 0)).add
      ((integrableOn_wedge_weight_pd hdec s 0 0 1).add
        (integrableOn_wedge_weight_pd hdec s 1 0 1))
  have hG2_int : IntegrableOn G2 (wedgeHalfSpace 0) :=
    integrableOn_wedge_weight_entry hdec s 2 0
  have hDG2_int : IntegrableOn (fun z => fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1))
      (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1)) =
        fun z => z 0 * pd 2 (fun y => T y 2 0) (p z) := funext hDG2
    rw [hfun]
    exact integrableOn_wedge_weight_pd hdec s 2 0 2
  have hG3_int : IntegrableOn G3 (wedgeHalfSpace 0) :=
    integrableOn_wedge_weight_entry hdec s 3 0
  have hDG3_int : IntegrableOn (fun z => fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1))
      (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1)) =
        fun z => z 0 * pd 3 (fun y => T y 3 0) (p z) := funext hDG3
    rw [hfun]
    exact integrableOn_wedge_weight_pd hdec s 3 0 3
  have hintG0 : ∫ z in wedgeHalfSpace 0, fderiv ℝ G0 z (Pi.single 0 1) = 0 := by
    rw [integral_wedgeHalfSpace_pd0_eq hG0_C1 hG0_int hDG0_int]
    have h0 : (fun y : Fin 2 → ℝ => G0 (Fin.cons 0 y)) = fun _ => 0 := by
      funext y; simp [G0]
    rw [h0, integral_zero, neg_zero]
  have hintG2 : ∫ z in wedgeHalfSpace 0, fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1) = 0 :=
    integral_pd_transverse_eq_zero 0 hG2_C1 hG2_int hDG2_int
  have hintG3 : ∫ z in wedgeHalfSpace 0, fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1) = 0 :=
    integral_pd_transverse_eq_zero 1 hG3_C1 hG3_int hDG3_int
  have hpt_id (z : Fin 3 → ℝ) :
      z 0 * (pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
          pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) =
        (fderiv ℝ G0 z (Pi.single 0 1) +
          fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1) +
          fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1)) -
          quad (T (p z)) stdTimeVec stdNullVec := by
    rw [← slicePoint_shift_eq, hcons0 z, hDG0 z, hDG2 z, hDG3 z,
      quad_stdTimeVec_stdNullVec, hsym01 (p z)]
    ring
  have hquad_int : IntegrableOn (fun z => quad (T (p z)) stdTimeVec stdNullVec)
      (wedgeHalfSpace 0) := by
    have hfun : (fun z => quad (T (p z)) stdTimeVec stdNullVec) =
        fun z => T (p z) 0 0 + T (p z) 0 1 := funext fun z => quad_stdTimeVec_stdNullVec _
    rw [hfun]
    exact (integrableOn_wedge_entry hdec s 0 0).add (integrableOn_wedge_entry hdec s 0 1)
  have hvol : ∫ z in wedgeHalfSpace 0,
      z 0 * (pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) =
      -(∫ z in wedgeHalfSpace 0, quad (T (p z)) stdTimeVec stdNullVec) := by
    have h02_int : IntegrableOn
        (fun z => fderiv ℝ G0 z (Pi.single 0 1) + fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1))
        (wedgeHalfSpace 0) := hDG0_int.add hDG2_int
    have h023_int : IntegrableOn
        (fun z => fderiv ℝ G0 z (Pi.single 0 1) + fderiv ℝ G2 z (Pi.single (0 : Fin 2).succ 1) +
          fderiv ℝ G3 z (Pi.single (1 : Fin 2).succ 1))
        (wedgeHalfSpace 0) := h02_int.add hDG3_int
    rw [integral_congr_ae (ae_of_all _ hpt_id),
      integral_sub h023_int hquad_int,
      integral_add h02_int hDG3_int,
      integral_add hDG0_int hDG2_int, hintG0, hintG2, hintG3]
    ring
  rw [hvol]
  unfold nullRayWedgeEnergyFlux
  rw [setIntegral_wedgeHalfSpace_shift s]
  ring

theorem nullRayWedgeEnergy_hasDerivAt
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T s) s := by
  let μ : Measure (Fin 3 → ℝ) := volume.restrict (wedgeHalfSpace 0)
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun τ z =>
    z 0 * T (slicePoint 0 z + τ • stdNullVec) 0 0
  let F' : ℝ → (Fin 3 → ℝ) → ℝ := fun τ z =>
    z 0 * (pd 0 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec) +
      pd 1 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec))
  have hrew (τ : ℝ) : nullRayWedgeEnergy T τ = 2 * Real.pi * ∫ z, F τ z ∂μ := by
    unfold nullRayWedgeEnergy
    rw [setIntegral_wedgeHalfSpace_shift τ]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_pi_apply 0))
      fun z _ => ?_
    have hz : ((z + Pi.single 0 τ : Fin 3 → ℝ) 0) - τ = z 0 := by simp
    rw [hz, slicePoint_shift_eq]
  have hR : 0 ≤ |s| + 1 := by positivity
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec hR
  have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s one_pos
  have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) μ := by
    refine Filter.Eventually.of_forall fun τ => ?_
    have hfun : F τ = fun z => z 0 * T (slicePoint τ (z + Pi.single 0 τ)) 0 0 :=
      funext fun z => by simp only [F, slicePoint_shift_eq]
    rw [hfun]
    exact ((continuous_apply 0).mul (continuous_slice_entry hdec.1 τ 0 0)).aestronglyMeasurable
  have hF_int : Integrable (F s) μ := by
    have hfun : F s = fun z => z 0 * T (slicePoint s (z + Pi.single 0 s)) 0 0 :=
      funext fun z => by simp only [F, slicePoint_shift_eq]
    rw [hfun]
    exact integrableOn_wedge_weight_entry hdec s 0 0
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have hfun : F' s = fun z =>
        z 0 * (pd 0 (fun y => T y 0 0) (slicePoint s (z + Pi.single 0 s)) +
          pd 1 (fun y => T y 0 0) (slicePoint s (z + Pi.single 0 s))) :=
      funext fun z => by simp only [F', slicePoint_shift_eq]
    rw [hfun]
    exact ((continuous_apply 0).mul
      ((continuous_slice_pd hdec.1 s 0 0 0).add
        (continuous_slice_pd hdec.1 s 0 0 1))).aestronglyMeasurable
  have hbound_int : Integrable (fun z : Fin 3 → ℝ => (2 * K) * ((1 + ‖z‖) ^ 4)⁻¹) μ :=
    (integrable_inv_one_add_norm_pow_four_fin3.const_mul (2 * K)).integrableOn
  have hbound : ∀ᵐ z ∂μ, ∀ τ ∈ Metric.ball s 1, ‖F' τ z‖ ≤ (2 * K) * ((1 + ‖z‖) ^ 4)⁻¹ := by
    refine ae_of_all _ fun z τ hτ => ?_
    have hτR : |τ| ≤ |s| + 1 := by
      have hdist : |τ - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      have htri : |τ| ≤ |τ - s| + |s| := by
        simpa [sub_add_cancel] using abs_add_le (τ - s) s
      linarith
    set v0 : ℝ := pd 0 (fun y => T y 0 0) (slicePoint τ (z + Pi.single 0 τ))
    set v1 : ℝ := pd 1 (fun y => T y 0 0) (slicePoint τ (z + Pi.single 0 τ))
    have hb0 : |v0| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 0 0).2
    have hb1 : |v1| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 0 1).2
    have hz0 : |z 0| ≤ 1 + ‖z‖ := by
      have h := norm_le_pi_norm z 0
      rw [Real.norm_eq_abs] at h
      linarith
    rw [Real.norm_eq_abs]
    change |z 0 * (pd 0 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec) +
      pd 1 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec))| ≤ _
    rw [← slicePoint_shift_eq, abs_mul]
    have hsum : |v0 + v1| ≤ (2 * K) * ((1 + ‖z‖) ^ 5)⁻¹ := by
      calc |v0 + v1|
          ≤ |v0| + |v1| := abs_add_le v0 v1
        _ ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ + K * ((1 + ‖z‖) ^ 5)⁻¹ := add_le_add hb0 hb1
        _ = (2 * K) * ((1 + ‖z‖) ^ 5)⁻¹ := by ring
    have h1z : (0 : ℝ) < 1 + ‖z‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)
    calc |z 0| * |v0 + v1|
        ≤ (1 + ‖z‖) * ((2 * K) * ((1 + ‖z‖) ^ 5)⁻¹) :=
          mul_le_mul hz0 hsum (abs_nonneg (v0 + v1)) h1z.le
      _ = (2 * K) * ((1 + ‖z‖) ^ 4)⁻¹ := by
          have hpos : (1 + ‖z‖) ≠ 0 := h1z.ne'
          field_simp [hpos]
  have hdiff : ∀ᵐ z ∂μ, ∀ τ ∈ Metric.ball s 1, HasDerivAt (F · z) (F' τ z) τ := by
    refine ae_of_all _ fun z τ _ => ?_
    exact (hasDerivAt_along_stdNullVec (hdec.1 0 0) (slicePoint 0 z) τ).const_mul (z 0)
  have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hS_deriv : HasDerivAt (nullRayWedgeEnergy T) (2 * Real.pi * ∫ z, F' s z ∂μ) s := by
    have hfun : nullRayWedgeEnergy T = fun τ => 2 * Real.pi * ∫ z, F τ z ∂μ := funext hrew
    rw [hfun]
    exact hpar.const_mul (2 * Real.pi)
  have heval : 2 * Real.pi * ∫ z, F' s z ∂μ = nullRayWedgeEnergyFlux T s :=
    nullRayWedgeEnergy_deriv_eval hsym hcons hdec s
  rw [heval] at hS_deriv
  exact hS_deriv

private theorem nullRayWedgeEnergyFlux_deriv_eval
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    -2 * Real.pi * ∫ z in wedgeHalfSpace 0,
      ((pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) +
      (pd 0 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec))) =
      nullRayPlaneEnergyIntegral T s := by
  let p (z : Fin 3 → ℝ) : MinkowskiSpace := slicePoint s (z + Pi.single 0 s)
  have hcons_nu (z : Fin 3 → ℝ) (ν : Fin 4) :
      pd 0 (fun y => T y 0 ν) (p z) =
        pd 1 (fun y => T y 1 ν) (p z) +
        pd 2 (fun y => T y 2 ν) (p z) +
        pd 3 (fun y => T y 3 ν) (p z) := by
    have hc := hcons (p z) ν
    simp only [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply] at hc
    norm_num at hc
    linarith
  have hsp_smooth : ContDiff ℝ 1 p := by
    refine contDiff_pi.mpr fun a => ?_
    fin_cases a
    · exact contDiff_const
    · exact (ContinuousLinearMap.proj (0 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
    · exact (ContinuousLinearMap.proj (1 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
    · exact (ContinuousLinearMap.proj (2 : Fin 3) :
        (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.add contDiff_const
  let H0 : (Fin 3 → ℝ) → ℝ := fun z => quad (T (p z)) stdNullVec stdNullVec
  let H2 : (Fin 3 → ℝ) → ℝ := fun z => T (p z) 2 0 + T (p z) 2 1
  let H3 : (Fin 3 → ℝ) → ℝ := fun z => T (p z) 3 0 + T (p z) 3 1
  have hH0_eq : H0 = fun z => T (p z) 0 0 + T (p z) 0 1 + T (p z) 1 0 + T (p z) 1 1 :=
    funext fun z => quad_stdNullVec_stdNullVec _
  have hH0_C1 : ContDiff ℝ 1 H0 := by
    rw [hH0_eq]
    exact ((((hdec.1 0 0).comp hsp_smooth).add ((hdec.1 0 1).comp hsp_smooth)).add
      ((hdec.1 1 0).comp hsp_smooth)).add ((hdec.1 1 1).comp hsp_smooth)
  have hH2_C1 : ContDiff ℝ 1 H2 :=
    ((hdec.1 2 0).comp hsp_smooth).add ((hdec.1 2 1).comp hsp_smooth)
  have hH3_C1 : ContDiff ℝ 1 H3 :=
    ((hdec.1 3 0).comp hsp_smooth).add ((hdec.1 3 1).comp hsp_smooth)
  have hDH0 (z : Fin 3 → ℝ) :
      fderiv ℝ H0 z (Pi.single 0 1) =
        pd 1 (fun y => T y 0 0) (p z) + pd 1 (fun y => T y 0 1) (p z) +
        pd 1 (fun y => T y 1 0) (p z) + pd 1 (fun y => T y 1 1) (p z) := by
    have hd (a b : Fin 4) : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) a b) z :=
      ((hdec.1 a b).comp hsp_smooth).differentiable one_ne_zero z
    rw [hH0_eq]
    have hsum : fderiv ℝ (fun z => T (p z) 0 0 + T (p z) 0 1 + T (p z) 1 0 + T (p z) 1 1) z =
        fderiv ℝ (fun w => T (p w) 0 0) z + fderiv ℝ (fun w => T (p w) 0 1) z +
        fderiv ℝ (fun w => T (p w) 1 0) z + fderiv ℝ (fun w => T (p w) 1 1) z :=
      ((((hd 0 0).hasFDerivAt.add (hd 0 1).hasFDerivAt).add
        (hd 1 0).hasFDerivAt).add (hd 1 1).hasFDerivAt).fderiv
    have hev := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) hsum
    rw [hev]
    change fderiv ℝ (fun w => T (p w) 0 0) z (Pi.single 0 1) +
        fderiv ℝ (fun w => T (p w) 0 1) z (Pi.single 0 1) +
        fderiv ℝ (fun w => T (p w) 1 0) z (Pi.single 0 1) +
        fderiv ℝ (fun w => T (p w) 1 1) z (Pi.single 0 1) = _
    rw [fderiv_slice_comp _ (hdec.1 0 0) s z 0, fderiv_slice_comp _ (hdec.1 0 1) s z 0,
      fderiv_slice_comp _ (hdec.1 1 0) s z 0, fderiv_slice_comp _ (hdec.1 1 1) s z 0]
    rfl
  have hDH2 (z : Fin 3 → ℝ) :
      fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1) =
        pd 2 (fun y => T y 2 0) (p z) + pd 2 (fun y => T y 2 1) (p z) := by
    have hd (a b : Fin 4) : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) a b) z :=
      ((hdec.1 a b).comp hsp_smooth).differentiable one_ne_zero z
    have hsum : fderiv ℝ H2 z =
        fderiv ℝ (fun w => T (p w) 2 0) z + fderiv ℝ (fun w => T (p w) 2 1) z :=
      ((hd 2 0).hasFDerivAt.add (hd 2 1).hasFDerivAt).fderiv
    have hev := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single (0 : Fin 2).succ 1)) hsum
    rw [hev]
    change fderiv ℝ (fun w => T (p w) 2 0) z (Pi.single (1 : Fin 3) 1) +
        fderiv ℝ (fun w => T (p w) 2 1) z (Pi.single (1 : Fin 3) 1) = _
    rw [fderiv_slice_comp _ (hdec.1 2 0) s z 1, fderiv_slice_comp _ (hdec.1 2 1) s z 1]
    rfl
  have hDH3 (z : Fin 3 → ℝ) :
      fderiv ℝ H3 z (Pi.single (1 : Fin 2).succ 1) =
        pd 3 (fun y => T y 3 0) (p z) + pd 3 (fun y => T y 3 1) (p z) := by
    have hd (a b : Fin 4) : DifferentiableAt ℝ (fun w : Fin 3 → ℝ => T (p w) a b) z :=
      ((hdec.1 a b).comp hsp_smooth).differentiable one_ne_zero z
    have hsum : fderiv ℝ H3 z =
        fderiv ℝ (fun w => T (p w) 3 0) z + fderiv ℝ (fun w => T (p w) 3 1) z :=
      ((hd 3 0).hasFDerivAt.add (hd 3 1).hasFDerivAt).fderiv
    have hev := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single (1 : Fin 2).succ 1)) hsum
    rw [hev]
    change fderiv ℝ (fun w => T (p w) 3 0) z (Pi.single (2 : Fin 3) 1) +
        fderiv ℝ (fun w => T (p w) 3 1) z (Pi.single (2 : Fin 3) 1) = _
    rw [fderiv_slice_comp _ (hdec.1 3 0) s z 2, fderiv_slice_comp _ (hdec.1 3 1) s z 2]
    rfl
  have hH0_int : IntegrableOn H0 (wedgeHalfSpace 0) := by
    rw [hH0_eq]
    exact (((integrableOn_wedge_entry hdec s 0 0).add (integrableOn_wedge_entry hdec s 0 1)).add
      (integrableOn_wedge_entry hdec s 1 0)).add (integrableOn_wedge_entry hdec s 1 1)
  have hDH0_int : IntegrableOn (fun z => fderiv ℝ H0 z (Pi.single 0 1)) (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ H0 z (Pi.single 0 1)) =
        fun z => pd 1 (fun y => T y 0 0) (p z) + pd 1 (fun y => T y 0 1) (p z) +
          pd 1 (fun y => T y 1 0) (p z) + pd 1 (fun y => T y 1 1) (p z) := funext hDH0
    rw [hfun]
    exact (((integrableOn_wedge_pd hdec s 0 0 1).add (integrableOn_wedge_pd hdec s 0 1 1)).add
      (integrableOn_wedge_pd hdec s 1 0 1)).add (integrableOn_wedge_pd hdec s 1 1 1)
  have hH2_int : IntegrableOn H2 (wedgeHalfSpace 0) :=
    (integrableOn_wedge_entry hdec s 2 0).add (integrableOn_wedge_entry hdec s 2 1)
  have hDH2_int : IntegrableOn (fun z => fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1))
      (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1)) =
        fun z => pd 2 (fun y => T y 2 0) (p z) + pd 2 (fun y => T y 2 1) (p z) := funext hDH2
    rw [hfun]
    exact (integrableOn_wedge_pd hdec s 2 0 2).add (integrableOn_wedge_pd hdec s 2 1 2)
  have hH3_int : IntegrableOn H3 (wedgeHalfSpace 0) :=
    (integrableOn_wedge_entry hdec s 3 0).add (integrableOn_wedge_entry hdec s 3 1)
  have hDH3_int : IntegrableOn (fun z => fderiv ℝ H3 z (Pi.single (1 : Fin 2).succ 1))
      (wedgeHalfSpace 0) := by
    have hfun : (fun z => fderiv ℝ H3 z (Pi.single (1 : Fin 2).succ 1)) =
        fun z => pd 3 (fun y => T y 3 0) (p z) + pd 3 (fun y => T y 3 1) (p z) := funext hDH3
    rw [hfun]
    exact (integrableOn_wedge_pd hdec s 3 0 3).add (integrableOn_wedge_pd hdec s 3 1 3)
  have hintH0 : ∫ z in wedgeHalfSpace 0, fderiv ℝ H0 z (Pi.single 0 1) =
      -(∫ y : Fin 2 → ℝ, quad (T (stdEdgeParam s y)) stdNullVec stdNullVec) := by
    rw [integral_wedgeHalfSpace_pd0_eq hH0_C1 hH0_int hDH0_int]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hpt : p (Fin.cons 0 y) = stdEdgeParam s y := by
      ext a
      fin_cases a
      · rfl
      · change ((Fin.cons 0 y + Pi.single 0 s : Fin 3 → ℝ) 0) = s
        simp
      · change ((Fin.cons 0 y + Pi.single 0 s : Fin 3 → ℝ) 1) = y 0
        simp
      · change ((Fin.cons 0 y + Pi.single 0 s : Fin 3 → ℝ) 2) = y 1
        simp only [Pi.add_apply, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
        rfl
    simp only [H0, hpt]
  have hintH2 : ∫ z in wedgeHalfSpace 0, fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1) = 0 :=
    integral_pd_transverse_eq_zero 0 hH2_C1 hH2_int hDH2_int
  have hintH3 : ∫ z in wedgeHalfSpace 0, fderiv ℝ H3 z (Pi.single (1 : Fin 2).succ 1) = 0 :=
    integral_pd_transverse_eq_zero 1 hH3_C1 hH3_int hDH3_int
  have hpt_id (z : Fin 3 → ℝ) :
      ((pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
          pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) +
        (pd 0 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec) +
          pd 1 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec))) =
        fderiv ℝ H0 z (Pi.single 0 1) +
          fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1) +
          fderiv ℝ H3 z (Pi.single (1 : Fin 2).succ 1) := by
    rw [← slicePoint_shift_eq, hcons_nu z 0, hcons_nu z 1, hDH0 z, hDH2 z, hDH3 z]
    ring
  have hvol : ∫ z in wedgeHalfSpace 0,
      ((pd 0 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 0) (slicePoint 0 z + s • stdNullVec)) +
      (pd 0 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec) +
        pd 1 (fun y => T y 0 1) (slicePoint 0 z + s • stdNullVec))) =
      -(∫ y : Fin 2 → ℝ, quad (T (stdEdgeParam s y)) stdNullVec stdNullVec) := by
    have h02_int : IntegrableOn
        (fun z => fderiv ℝ H0 z (Pi.single 0 1) + fderiv ℝ H2 z (Pi.single (0 : Fin 2).succ 1))
        (wedgeHalfSpace 0) := hDH0_int.add hDH2_int
    rw [integral_congr_ae (ae_of_all _ hpt_id),
      integral_add h02_int hDH3_int,
      integral_add hDH0_int hDH2_int, hintH0, hintH2, hintH3]
    ring
  rw [hvol]
  unfold nullRayPlaneEnergyIntegral
  ring

theorem nullRayWedgeEnergy_hasSecondDerivAt
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    HasDerivAt (nullRayWedgeEnergyFlux T) (nullRayPlaneEnergyIntegral T s) s ∧
    HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T s) s ∧
    deriv (deriv (nullRayWedgeEnergy T)) s = nullRayPlaneEnergyIntegral T s := by
  let μ : Measure (Fin 3 → ℝ) := volume.restrict (wedgeHalfSpace 0)
  let F : ℝ → (Fin 3 → ℝ) → ℝ := fun τ z =>
    T (slicePoint 0 z + τ • stdNullVec) 0 0 + T (slicePoint 0 z + τ • stdNullVec) 0 1
  let F' : ℝ → (Fin 3 → ℝ) → ℝ := fun τ z =>
    (pd 0 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec) +
      pd 1 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec)) +
    (pd 0 (fun y => T y 0 1) (slicePoint 0 z + τ • stdNullVec) +
      pd 1 (fun y => T y 0 1) (slicePoint 0 z + τ • stdNullVec))
  have hrew (τ : ℝ) : nullRayWedgeEnergyFlux T τ = -2 * Real.pi * ∫ z, F τ z ∂μ := by
    unfold nullRayWedgeEnergyFlux
    rw [setIntegral_wedgeHalfSpace_shift τ]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_pi_apply 0))
      fun z _ => ?_
    rw [slicePoint_shift_eq, quad_stdTimeVec_stdNullVec]
  have hR : 0 ≤ |s| + 1 := by positivity
  obtain ⟨K, _, hK⟩ := slice_decay_shifted_bound hdec hR
  have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s one_pos
  have hF_meas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (F τ) μ := by
    refine Filter.Eventually.of_forall fun τ => ?_
    have hfun : F τ = fun z =>
        T (slicePoint τ (z + Pi.single 0 τ)) 0 0 + T (slicePoint τ (z + Pi.single 0 τ)) 0 1 :=
      funext fun z => by simp only [F, slicePoint_shift_eq]
    rw [hfun]
    exact ((continuous_slice_entry hdec.1 τ 0 0).add
      (continuous_slice_entry hdec.1 τ 0 1)).aestronglyMeasurable
  have hF_int : Integrable (F s) μ := by
    have hfun : F s = fun z =>
        T (slicePoint s (z + Pi.single 0 s)) 0 0 + T (slicePoint s (z + Pi.single 0 s)) 0 1 :=
      funext fun z => by simp only [F, slicePoint_shift_eq]
    rw [hfun]
    exact (integrableOn_wedge_entry hdec s 0 0).add (integrableOn_wedge_entry hdec s 0 1)
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have hfun : F' s = fun z =>
        (pd 0 (fun y => T y 0 0) (slicePoint s (z + Pi.single 0 s)) +
          pd 1 (fun y => T y 0 0) (slicePoint s (z + Pi.single 0 s))) +
        (pd 0 (fun y => T y 0 1) (slicePoint s (z + Pi.single 0 s)) +
          pd 1 (fun y => T y 0 1) (slicePoint s (z + Pi.single 0 s))) :=
      funext fun z => by simp only [F', slicePoint_shift_eq]
    rw [hfun]
    exact (((continuous_slice_pd hdec.1 s 0 0 0).add (continuous_slice_pd hdec.1 s 0 0 1)).add
      ((continuous_slice_pd hdec.1 s 0 1 0).add
        (continuous_slice_pd hdec.1 s 0 1 1))).aestronglyMeasurable
  have hbound_int : Integrable (fun z : Fin 3 → ℝ => (4 * K) * ((1 + ‖z‖) ^ 5)⁻¹) μ :=
    (integrable_inv_one_add_norm_pow_five_fin3.const_mul (4 * K)).integrableOn
  have hbound : ∀ᵐ z ∂μ, ∀ τ ∈ Metric.ball s 1, ‖F' τ z‖ ≤ (4 * K) * ((1 + ‖z‖) ^ 5)⁻¹ := by
    refine ae_of_all _ fun z τ hτ => ?_
    have hτR : |τ| ≤ |s| + 1 := by
      have hdist : |τ - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      have htri : |τ| ≤ |τ - s| + |s| := by
        simpa [sub_add_cancel] using abs_add_le (τ - s) s
      linarith
    set v00 : ℝ := pd 0 (fun y => T y 0 0) (slicePoint τ (z + Pi.single 0 τ))
    set v01 : ℝ := pd 1 (fun y => T y 0 0) (slicePoint τ (z + Pi.single 0 τ))
    set v10 : ℝ := pd 0 (fun y => T y 0 1) (slicePoint τ (z + Pi.single 0 τ))
    set v11 : ℝ := pd 1 (fun y => T y 0 1) (slicePoint τ (z + Pi.single 0 τ))
    have hb00 : |v00| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 0 0).2
    have hb01 : |v01| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 0 1).2
    have hb10 : |v10| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 1 0).2
    have hb11 : |v11| ≤ K * ((1 + ‖z‖) ^ 5)⁻¹ := (hK hτR z 0 1 1).2
    rw [Real.norm_eq_abs]
    change |(pd 0 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec) +
        pd 1 (fun y => T y 0 0) (slicePoint 0 z + τ • stdNullVec)) +
      (pd 0 (fun y => T y 0 1) (slicePoint 0 z + τ • stdNullVec) +
        pd 1 (fun y => T y 0 1) (slicePoint 0 z + τ • stdNullVec))| ≤ _
    rw [← slicePoint_shift_eq]
    calc |(v00 + v01) + (v10 + v11)|
        ≤ |v00 + v01| + |v10 + v11| := abs_add_le (v00 + v01) (v10 + v11)
      _ ≤ (|v00| + |v01|) + (|v10| + |v11|) :=
          add_le_add (abs_add_le v00 v01) (abs_add_le v10 v11)
      _ ≤ (K * ((1 + ‖z‖) ^ 5)⁻¹ + K * ((1 + ‖z‖) ^ 5)⁻¹) +
          (K * ((1 + ‖z‖) ^ 5)⁻¹ + K * ((1 + ‖z‖) ^ 5)⁻¹) :=
          add_le_add (add_le_add hb00 hb01) (add_le_add hb10 hb11)
      _ = (4 * K) * ((1 + ‖z‖) ^ 5)⁻¹ := by ring
  have hdiff : ∀ᵐ z ∂μ, ∀ τ ∈ Metric.ball s 1, HasDerivAt (F · z) (F' τ z) τ := by
    refine ae_of_all _ fun z τ _ => ?_
    exact (hasDerivAt_along_stdNullVec (hdec.1 0 0) (slicePoint 0 z) τ).add
      (hasDerivAt_along_stdNullVec (hdec.1 0 1) (slicePoint 0 z) τ)
  have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hball hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hflux_deriv : HasDerivAt (nullRayWedgeEnergyFlux T) (-2 * Real.pi * ∫ z, F' s z ∂μ) s := by
    have hfun : nullRayWedgeEnergyFlux T = fun τ => -2 * Real.pi * ∫ z, F τ z ∂μ := funext hrew
    rw [hfun]
    exact hpar.const_mul (-2 * Real.pi)
  have heval : -2 * Real.pi * ∫ z, F' s z ∂μ = nullRayPlaneEnergyIntegral T s :=
    nullRayWedgeEnergyFlux_deriv_eval hcons hdec s
  rw [heval] at hflux_deriv
  have hderiv_eq : deriv (nullRayWedgeEnergy T) = nullRayWedgeEnergyFlux T :=
    funext fun τ => (nullRayWedgeEnergy_hasDerivAt hsym hcons hdec τ).deriv
  refine ⟨hflux_deriv, ?_, ?_⟩
  · rwa [hderiv_eq]
  · rw [hderiv_eq]
    exact hflux_deriv.deriv

theorem nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hDOM : SatisfiesDominantEnergyCondition T)
    (s : ℝ) :
    nullRayWedgeEnergyFlux T s ≤ 0 := by
  have ht : IsFutureCausal stdTimeVec := by
    refine ⟨by simp [stdTimeVec], ?_⟩
    rw [quad_minkowskiMat_expand]
    simp [stdTimeVec]
  have hk : IsFutureCausal stdNullVec := by
    refine ⟨by simp [stdNullVec], ?_⟩
    rw [quad_minkowskiMat_expand]
    simp [stdNullVec]
  have hint_nn : 0 ≤ ∫ x in wedgeHalfSpace s,
      quad (T (slicePoint s x)) stdTimeVec stdNullVec :=
    setIntegral_nonneg (measurableSet_lt measurable_const (measurable_pi_apply 0))
      fun x _ => hDOM (slicePoint s x) stdTimeVec stdNullVec ht hk
  unfold nullRayWedgeEnergyFlux
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  nlinarith

theorem nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (hDOM : SatisfiesDominantEnergyCondition T) :
    Antitone (nullRayWedgeEnergy T) := by
  refine antitone_of_deriv_nonpos
    (fun s => (nullRayWedgeEnergy_hasDerivAt hsym hcons hdec s).differentiableAt)
    fun s => ?_
  rw [(nullRayWedgeEnergy_hasDerivAt hsym hcons hdec s).deriv]
  exact nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition hDOM s

theorem kleinGordon_nullRayWedgeEnergy_derivatives
    {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay φ)
    (s : ℝ) :
    let T := canonicalScalarStressEnergy M φ
    HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T s) s ∧
    nullRayWedgeEnergyFlux T s ≤ 0 ∧
    HasDerivAt (nullRayWedgeEnergyFlux T) (nullRayPlaneEnergyIntegral T s) s ∧
    HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T s) s ∧
    deriv (deriv (nullRayWedgeEnergy T)) s = nullRayPlaneEnergyIntegral T s ∧
    0 ≤ nullRayPlaneEnergyIntegral T s := by
  intro T
  have hsym : ∀ x, (T x)ᵀ = T x := canonicalScalarStressEnergy_symm M φ
  have hcons : FlatConserved T := canonicalScalarStressEnergy_conserved hkg
  have hTdec : HasLocallyUniformTensorSliceDecay T := canonicalScalarStressEnergy_sliceDecay hdec
  have hDOM : SatisfiesDominantEnergyCondition T :=
    canonicalScalarStressEnergy_dominantEnergyCondition M φ
  obtain ⟨h2a, h2b, h2c⟩ := nullRayWedgeEnergy_hasSecondDerivAt hsym hcons hTdec s
  have hnull : quad minkowskiMat stdNullVec stdNullVec = 0 := by
    rw [quad_minkowskiMat_expand]
    simp [stdNullVec]
  have hnn : 0 ≤ nullRayPlaneEnergyIntegral T s := by
    unfold nullRayPlaneEnergyIntegral
    refine mul_nonneg (by positivity) (integral_nonneg fun y => ?_)
    rw [canonicalScalarStressEnergy_quad_null M φ (stdEdgeParam s y) stdNullVec hnull]
    exact sq_nonneg _
  exact ⟨nullRayWedgeEnergy_hasDerivAt hsym hcons hTdec s,
    nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition hDOM s, h2a, h2b, h2c, hnn⟩

theorem kleinGordon_nullRayWedgeEnergy_antitone
    {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay φ) :
    Antitone (nullRayWedgeEnergy (canonicalScalarStressEnergy M φ)) :=
  nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
    (canonicalScalarStressEnergy_symm M φ)
    (canonicalScalarStressEnergy_conserved hkg)
    (canonicalScalarStressEnergy_sliceDecay hdec)
    (canonicalScalarStressEnergy_dominantEnergyCondition M φ)

theorem kleinGordon_schwartzSlices_nullRayWedgeEnergy_derivatives
    {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hsch : HasLocallyUniformSchwartzSlices φ)
    (s : ℝ) :
    let T := canonicalScalarStressEnergy M φ
    HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T s) s ∧
    nullRayWedgeEnergyFlux T s ≤ 0 ∧
    HasDerivAt (nullRayWedgeEnergyFlux T) (nullRayPlaneEnergyIntegral T s) s ∧
    HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T s) s ∧
    deriv (deriv (nullRayWedgeEnergy T)) s = nullRayPlaneEnergyIntegral T s ∧
    0 ≤ nullRayPlaneEnergyIntegral T s :=
  kleinGordon_nullRayWedgeEnergy_derivatives hkg
    (hasLocallyUniformSliceDecay_of_schwartzSlices hsch) s

end StandardWedgeDerivatives

section PoincareWedgeDerivatives

private theorem differentiable_of_pullbackTensor_contDiff
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hC1 : ∀ a b : Fin 4, ContDiff ℝ 1 (fun z => pullbackTensor g T z a b)) :
    ∀ a b : Fin 4, Differentiable ℝ (fun x => T x a b) := by
  intro a b
  have hrec (x : MinkowskiSpace) :
      T x a b =
        ((g.2⁻¹).val.transpose * pullbackTensor g T (poincarePoint g⁻¹ x) * (g.2⁻¹).val) a b := by
    simp only [pullbackTensor, poincarePoint_inv_right]
    have hL : (g.2⁻¹).val.transpose * g.2.val.transpose = 1 := by
      rw [← Matrix.transpose_mul, ← RestrictedLorentzGroup.mul_val, mul_inv_cancel,
        RestrictedLorentzGroup.one_val, Matrix.transpose_one]
    have hR : g.2.val * (g.2⁻¹).val = 1 := by
      rw [← RestrictedLorentzGroup.mul_val, mul_inv_cancel, RestrictedLorentzGroup.one_val]
    have hmat :
        (g.2⁻¹).val.transpose * (g.2.val.transpose * T x * g.2.val) * (g.2⁻¹).val = T x := by
      calc (g.2⁻¹).val.transpose * (g.2.val.transpose * T x * g.2.val) * (g.2⁻¹).val
          = ((g.2⁻¹).val.transpose * g.2.val.transpose) * T x * (g.2.val * (g.2⁻¹).val) := by
            simp only [Matrix.mul_assoc]
        _ = T x := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    rw [hmat]
  have hfun : (fun x => T x a b) =
      fun x => ∑ c : Fin 4, ∑ d : Fin 4,
        ((g.2⁻¹).val c a * (g.2⁻¹).val d b) * pullbackTensor g T (poincarePoint g⁻¹ x) c d := by
    funext x
    rw [hrec x]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hfun]
  refine Differentiable.fun_sum fun c _ => Differentiable.fun_sum fun d _ => ?_
  exact (((hC1 c d).differentiable one_ne_zero).comp
    ((contDiff_poincarePoint g⁻¹).differentiable (by simp))).const_mul _

theorem poincareWedgeEnergy_derivatives
    (g : PoincareGroup)
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay (pullbackTensor g T))
    (s : ℝ) :
    HasDerivAt (poincareWedgeEnergy g T) (poincareWedgeEnergyFlux g T s) s ∧
    HasDerivAt (poincareWedgeEnergyFlux g T) (poincarePlaneEnergyIntegral g T s) s ∧
    HasDerivAt (deriv (poincareWedgeEnergy g T)) (poincarePlaneEnergyIntegral g T s) s ∧
    deriv (deriv (poincareWedgeEnergy g T)) s = poincarePlaneEnergyIntegral g T s := by
  have hdiff : ∀ a b : Fin 4, Differentiable ℝ (fun x => T x a b) :=
    differentiable_of_pullbackTensor_contDiff g hdec.1
  have hpsym : ∀ z, (pullbackTensor g T z)ᵀ = pullbackTensor g T z := pullbackTensor_symm g hsym
  have hpcons : FlatConserved (pullbackTensor g T) := pullbackTensor_conserved g hdiff hcons
  have hE : poincareWedgeEnergy g T = nullRayWedgeEnergy (pullbackTensor g T) :=
    funext (poincareWedgeEnergy_eq_pullback g T)
  have hF : poincareWedgeEnergyFlux g T = nullRayWedgeEnergyFlux (pullbackTensor g T) :=
    funext (poincareWedgeEnergyFlux_eq_pullback g T)
  have hP : poincarePlaneEnergyIntegral g T s = nullRayPlaneEnergyIntegral (pullbackTensor g T) s :=
    poincarePlaneEnergyIntegral_eq_pullback g T s
  rw [hE, hF, hP]
  obtain ⟨h2a, h2b, h2c⟩ := nullRayWedgeEnergy_hasSecondDerivAt hpsym hpcons hdec s
  exact ⟨nullRayWedgeEnergy_hasDerivAt hpsym hpcons hdec s, h2a, h2b, h2c⟩

theorem poincareWedgeEnergy_antitone_of_dominantEnergyCondition
    (g : PoincareGroup)
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay (pullbackTensor g T))
    (hDOM : SatisfiesDominantEnergyCondition T) :
    (∀ s : ℝ, poincareWedgeEnergyFlux g T s ≤ 0) ∧
    Antitone (poincareWedgeEnergy g T) := by
  have hdiff : ∀ a b : Fin 4, Differentiable ℝ (fun x => T x a b) :=
    differentiable_of_pullbackTensor_contDiff g hdec.1
  have hpsym : ∀ z, (pullbackTensor g T z)ᵀ = pullbackTensor g T z := pullbackTensor_symm g hsym
  have hpcons : FlatConserved (pullbackTensor g T) := pullbackTensor_conserved g hdiff hcons
  have hpDOM : SatisfiesDominantEnergyCondition (pullbackTensor g T) :=
    pullbackTensor_dominantEnergyCondition g hDOM
  have hE : poincareWedgeEnergy g T = nullRayWedgeEnergy (pullbackTensor g T) :=
    funext (poincareWedgeEnergy_eq_pullback g T)
  have hF : poincareWedgeEnergyFlux g T = nullRayWedgeEnergyFlux (pullbackTensor g T) :=
    funext (poincareWedgeEnergyFlux_eq_pullback g T)
  rw [hE, hF]
  exact ⟨fun s => nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition hpDOM s,
    nullRayWedgeEnergy_antitone_of_dominantEnergyCondition hpsym hpcons hdec hpDOM⟩

theorem kleinGordon_poincareWedgeEnergy_derivatives
    (g : PoincareGroup) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay (pullbackScalar g φ))
    (s : ℝ) :
    let T := canonicalScalarStressEnergy M φ
    HasDerivAt (poincareWedgeEnergy g T) (poincareWedgeEnergyFlux g T s) s ∧
    poincareWedgeEnergyFlux g T s ≤ 0 ∧
    HasDerivAt (poincareWedgeEnergyFlux g T) (poincarePlaneEnergyIntegral g T s) s ∧
    HasDerivAt (deriv (poincareWedgeEnergy g T)) (poincarePlaneEnergyIntegral g T s) s ∧
    deriv (deriv (poincareWedgeEnergy g T)) s = poincarePlaneEnergyIntegral g T s ∧
    0 ≤ poincarePlaneEnergyIntegral g T s := by
  intro T
  have hTpull : pullbackTensor g T = canonicalScalarStressEnergy M (pullbackScalar g φ) :=
    (canonicalScalarStressEnergy_pullback g M φ).symm
  have hE : poincareWedgeEnergy g T =
      nullRayWedgeEnergy (canonicalScalarStressEnergy M (pullbackScalar g φ)) := by
    funext τ
    rw [poincareWedgeEnergy_eq_pullback, hTpull]
  have hF : poincareWedgeEnergyFlux g T =
      nullRayWedgeEnergyFlux (canonicalScalarStressEnergy M (pullbackScalar g φ)) := by
    funext τ
    rw [poincareWedgeEnergyFlux_eq_pullback, hTpull]
  have hP : poincarePlaneEnergyIntegral g T s =
      nullRayPlaneEnergyIntegral (canonicalScalarStressEnergy M (pullbackScalar g φ)) s := by
    rw [poincarePlaneEnergyIntegral_eq_pullback, hTpull]
  rw [hE, hF, hP]
  exact kleinGordon_nullRayWedgeEnergy_derivatives (pullbackScalar_kleinGordon g hkg) hdec s

theorem kleinGordon_poincareCover_nullRay_secondDeriv
    (g : PoincareCover) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay (pullbackScalar (poincareCoverToGroup g) φ))
    (s : ℝ) :
    let T := canonicalScalarStressEnergy M φ
    let S := poincareWedgeEnergy (poincareCoverToGroup g) T
    HasDerivAt S (poincareWedgeEnergyFlux (poincareCoverToGroup g) T s) s ∧
    poincareWedgeEnergyFlux (poincareCoverToGroup g) T s ≤ 0 ∧
    HasDerivAt (deriv S)
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g)) s ∧
    deriv (deriv S) s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g) ∧
    0 ≤ deriv (deriv S) s := by
  intro T S
  obtain ⟨h1, hflux, _, h2, h2eq, hnn⟩ :=
    kleinGordon_poincareWedgeEnergy_derivatives (poincareCoverToGroup g) hkg hdec s
  have hplane : poincarePlaneEnergyIntegral (poincareCoverToGroup g) T s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g) := rfl
  rw [hplane] at h2 h2eq hnn
  refine ⟨h1, hflux, h2, h2eq, ?_⟩
  rw [h2eq]
  exact hnn

theorem kleinGordon_schwartzSlices_poincareCover_nullRay_secondDeriv
    (g : PoincareCover) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hsch : HasLocallyUniformSchwartzSlices (pullbackScalar (poincareCoverToGroup g) φ))
    (s : ℝ) :
    let T := canonicalScalarStressEnergy M φ
    let S := poincareWedgeEnergy (poincareCoverToGroup g) T
    HasDerivAt S (poincareWedgeEnergyFlux (poincareCoverToGroup g) T s) s ∧
    poincareWedgeEnergyFlux (poincareCoverToGroup g) T s ≤ 0 ∧
    HasDerivAt (deriv S)
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g)) s ∧
    deriv (deriv S) s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g) ∧
    0 ≤ deriv (deriv S) s :=
  kleinGordon_poincareCover_nullRay_secondDeriv g hkg
    (hasLocallyUniformSliceDecay_of_schwartzSlices hsch) s

theorem kleinGordon_poincareCover_nullRay_antitone
    (g : PoincareCover) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay (pullbackScalar (poincareCoverToGroup g) φ)) :
    Antitone (poincareWedgeEnergy (poincareCoverToGroup g) (canonicalScalarStressEnergy M φ)) := by
  have hE : poincareWedgeEnergy (poincareCoverToGroup g) (canonicalScalarStressEnergy M φ) =
      nullRayWedgeEnergy
        (canonicalScalarStressEnergy M (pullbackScalar (poincareCoverToGroup g) φ)) :=
    funext (poincareWedgeEnergy_canonicalScalar_eq_pullback (poincareCoverToGroup g) M φ)
  rw [hE]
  exact kleinGordon_nullRayWedgeEnergy_antitone
    (pullbackScalar_kleinGordon (poincareCoverToGroup g) hkg) hdec

end PoincareWedgeDerivatives

section ConcreteWitnessesAndControls

private def minkowskiToClassical : MinkowskiSpace ≃L[ℝ] PauliJordan.ClassicalParameter :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, WithLp.toLp 2 (fun i : Fin 3 => x i.succ))
      invFun := fun z => Fin.cons z.1 (WithLp.ofLp z.2)
      map_add' := fun _ _ => Prod.ext rfl (by ext i; rfl)
      map_smul' := fun _ _ => Prod.ext rfl (by ext i; rfl)
      left_inv := fun x => by
        ext a
        refine Fin.cases rfl (fun _ => rfl) a
      right_inv := fun z => by
        rcases z with ⟨t, x⟩
        exact Prod.ext rfl (by ext i; rfl) }

private theorem minkowskiToClassical_single_zero :
    minkowskiToClassical (Pi.single (0 : Fin 4) (1 : ℝ)) = PauliJordan.timeDirection := by
  refine Prod.ext (by simp [minkowskiToClassical, PauliJordan.timeDirection]) ?_
  ext i
  simp [minkowskiToClassical, PauliJordan.timeDirection]

private theorem minkowskiToClassical_single_succ (i : Fin 3) :
    minkowskiToClassical (Pi.single i.succ (1 : ℝ)) = PauliJordan.spaceDirection i := by
  refine Prod.ext (by simp [minkowskiToClassical, PauliJordan.spaceDirection]) ?_
  ext j
  change (Pi.single i.succ (1 : ℝ) : MinkowskiSpace) j.succ = EuclideanSpace.single i (1 : ℝ) j
  by_cases hij : j = i
  · subst hij
    simp
  · have hne : j.succ ≠ i.succ := fun h => hij (Fin.succ_inj.mp h)
    rw [Pi.single_eq_of_ne hne]
    simp [EuclideanSpace.single, hij]

private theorem pd_pd_eq_fderiv_fderiv {φ : MinkowskiSpace → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a b : Fin 4) (x : MinkowskiSpace) :
    pd a (pd b φ) x = fderiv ℝ (fderiv ℝ φ) x (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
  have hfderiv_smooth : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp)) x
  have hclm := hfderiv_smooth.hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)
  have hfun : (fun y => fderiv ℝ φ y (Pi.single b (1 : ℝ))) = pd b φ := rfl
  rw [hfun] at hclm
  rw [pd, hclm.fderiv]
  simp [ContinuousLinearMap.flip_apply]

theorem pauliJordanField_isKleinGordon
    (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) :
    IsKleinGordonSolution (2 * Real.pi * m) (pauliJordanField m hm h) := by
  have hsmooth : ContDiff ℝ ∞ (pauliJordanField m hm h) := by
    have hfun : pauliJordanField m hm h = PauliJordan.energyField m hm h ∘ minkowskiToClassical :=
      funext fun _ => rfl
    rw [hfun]
    exact (PauliJordan.contDiff_energyField m hm h).comp minkowskiToClassical.contDiff
  refine ⟨hsmooth, fun x => ?_⟩
  have haff (a : Fin 4) :
      pd a (pd a (pauliJordanField m hm h)) x =
        PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
          (minkowskiToClassical (Pi.single a (1 : ℝ)))
          (minkowskiToClassical (Pi.single a (1 : ℝ))) := by
    rw [pd_pd_eq_fderiv_fderiv hsmooth a a x]
    have hfun : (fun y : MinkowskiSpace =>
        PauliJordan.energyField m hm h (0 + minkowskiToClassical y)) =
        pauliJordanField m hm h := by
      funext y
      simp only [zero_add]
      rfl
    have h0 := PauliJordan.fieldHessian_affine m hm h
      minkowskiToClassical.toContinuousLinearMap 0 x
      (Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ))
    simp only [zero_add, ContinuousLinearEquiv.coe_coe] at h0
    rw [← hfun]
    simpa only [zero_add] using h0
  have hkg := PauliJordan.fieldHessian_kleinGordon m hm h (minkowskiToClassical x)
  simp only [Fin.sum_univ_three] at hkg
  have h1 : minkowskiToClassical (Pi.single (1 : Fin 4) (1 : ℝ)) = PauliJordan.spaceDirection 0 :=
    minkowskiToClassical_single_succ 0
  have h2 : minkowskiToClassical (Pi.single (2 : Fin 4) (1 : ℝ)) = PauliJordan.spaceDirection 1 :=
    minkowskiToClassical_single_succ 1
  have h3 : minkowskiToClassical (Pi.single (3 : Fin 4) (1 : ℝ)) = PauliJordan.spaceDirection 2 :=
    minkowskiToClassical_single_succ 2
  unfold flatDalembertian
  simp only [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply]
  norm_num
  rw [haff 0, haff 1, haff 2, haff 3, minkowskiToClassical_single_zero, h1, h2, h3]
  change -PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
      PauliJordan.timeDirection PauliJordan.timeDirection +
    PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
      (PauliJordan.spaceDirection 0) (PauliJordan.spaceDirection 0) +
    PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
      (PauliJordan.spaceDirection 1) (PauliJordan.spaceDirection 1) +
    PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
      (PauliJordan.spaceDirection 2) (PauliJordan.spaceDirection 2) =
    (2 * Real.pi * m) ^ 2 * PauliJordan.energyField m hm h (minkowskiToClassical x)
  linarith

private def onShellEnergyInv (m : ℝ) (hm : 0 < m) (p : PauliJordan.Momentum) : ℝ :=
  (onShellEnergy m hm p)⁻¹

private theorem onShellEnergy_inv_hasTemperateGrowth (m : ℝ) (hm : 0 < m) :
    Function.HasTemperateGrowth (onShellEnergyInv m hm) := by
  have heq : onShellEnergyInv m hm =
      fun p => m⁻¹ * ((fun x : PauliJordan.Momentum =>
        (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) (m⁻¹ • p)) := by
    funext p
    have hω : onShellEnergy m hm p = m * (1 + ‖m⁻¹ • p‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      simp only [onShellEnergy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
      have hsq : ‖p‖ ^ 2 + m ^ 2 = m ^ 2 * (1 + (m⁻¹ * ‖p‖) ^ 2) := by
        rw [mul_pow, inv_pow]
        field_simp [hm.ne']
        ring
      rw [hsq, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, Real.sqrt_eq_rpow]
    change (onShellEnergy m hm p)⁻¹ = _
    rw [hω, mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖m⁻¹ • p‖ ^ 2)]
  rw [heq]
  have hcomp : Function.HasTemperateGrowth
      ((fun x : PauliJordan.Momentum => (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∘
        (fun p : PauliJordan.Momentum => m⁻¹ • p)) :=
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ (-(1 / 2 : ℝ))).comp
      ((m⁻¹ • ContinuousLinearMap.id ℝ PauliJordan.Momentum).hasTemperateGrowth)
  exact (Function.HasTemperateGrowth.const m⁻¹).mul hcomp

private theorem hasTemperateGrowth_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : f.HasTemperateGrowth) :
    (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hf.1).2, fun n => ?_⟩
  obtain ⟨k, C, hC⟩ := hf.2 (n + 1)
  refine ⟨k, C, fun x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hC x

private theorem contDiff_exp_ofReal_mul_I {ψ : PauliJordan.Momentum → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : PauliJordan.Momentum => Complex.exp ((t * ψ p : ℝ) * Complex.I)) := by
  have heq : (fun p : PauliJordan.Momentum => Complex.exp ((t * ψ p : ℝ) * Complex.I)) =
      fun p => (Real.cos (t * ψ p) : ℂ) + (Real.sin (t * ψ p) : ℂ) * Complex.I := by
    funext p
    rw [Complex.exp_mul_I]
    simp
  rw [heq]
  have htψ : ContDiff ℝ ∞ (fun p : PauliJordan.Momentum => t * ψ p) := contDiff_const.mul hψ
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp htψ)).add
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp htψ)).mul contDiff_const)

private theorem norm_iteratedFDeriv_exp_ofReal_mul_I_uniform
    {ψ : PauliJordan.Momentum → ℝ} (hψ : ψ.HasTemperateGrowth) (R : ℝ) (hR : 0 ≤ R) :
    ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ p : PauliJordan.Momentum,
        ‖iteratedFDeriv ℝ n (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) p‖ ≤
          C * (1 + ‖p‖) ^ k := by
  let G : PauliJordan.Momentum → (PauliJordan.Momentum →L[ℝ] ℂ) :=
    fun q => Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ ψ q))
  have hG_tg : G.HasTemperateGrowth := by
    let T : (PauliJordan.Momentum →L[ℝ] ℝ) →L[ℝ] (PauliJordan.Momentum →L[ℝ] ℂ) :=
      (Complex.I : ℂ) • (ContinuousLinearMap.compL ℝ PauliJordan.Momentum ℝ ℂ Complex.ofRealCLM)
    have hfun : G = T ∘ fderiv ℝ ψ := rfl
    rw [hfun]
    exact T.hasTemperateGrowth.comp (hasTemperateGrowth_fderiv hψ)
  have hfderiv_e (t : ℝ) :
      fderiv ℝ (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) =
        fun q => t • (Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q) := by
    funext q
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ q) q := (hψ.1.differentiable (by simp) q).hasFDerivAt
    have htψ : HasFDerivAt (fun p => t * ψ p) (t • fderiv ℝ ψ q) q := hψd.const_mul t
    have h1 : HasFDerivAt (fun p => ((t * ψ p : ℝ) : ℂ) * Complex.I) (t • G q) q := by
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp q htψ).mul_const Complex.I
      have hL : Complex.I • (Complex.ofRealCLM.comp (t • fderiv ℝ ψ q)) = t • G q := by
        ext v
        change Complex.I * ((t * fderiv ℝ ψ q v : ℝ) : ℂ) =
          (t : ℝ) • (Complex.I * ((fderiv ℝ ψ q v : ℝ) : ℂ))
        rw [Complex.real_smul]
        push_cast
        ring
      have hfun_c : (fun p => (Complex.ofRealCLM ∘ fun p => t * ψ p) p * Complex.I) =
          fun p => ((t * ψ p : ℝ) : ℂ) * Complex.I := rfl
      rw [hfun_c, hL] at hc
      exact hc
    have hexp := ((Complex.hasDerivAt_exp
      (((t * ψ q : ℝ) : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp q h1
    have hfun_exp : (Complex.exp ∘ fun p => ((t * ψ p : ℝ) : ℂ) * Complex.I) =
        fun p => Complex.exp ((t * ψ p : ℝ) * Complex.I) := rfl
    rw [hfun_exp] at hexp
    rw [hexp.fderiv]
    ext v
    change ((t : ℝ) • G q v) * Complex.exp ((t * ψ q : ℝ) * Complex.I) =
      (t : ℝ) • (Complex.exp ((t * ψ q : ℝ) * Complex.I) * G q v)
    rw [Complex.real_smul, Complex.real_smul]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨0, 1, zero_le_one, fun t _ p => ?_⟩
      rw [norm_iteratedFDeriv_zero, Complex.norm_exp_ofReal_mul_I, pow_zero, mul_one]
    | succ m =>
      have hih (i : ℕ) (hi : i < m + 1) := ih i hi
      choose ki Ci hCi hbi using fun i : Fin (m + 1) => hih i.val i.isLt
      choose li Di hDi hGi using fun i : Fin (m + 1) =>
        hG_tg.norm_iteratedFDeriv_le_uniform (m - i.val)
      let K : ℕ := Finset.univ.sup fun i : Fin (m + 1) => ki i + li i
      let C : ℝ := R * ∑ i : Fin (m + 1), (m.choose i.val : ℝ) * Ci i * Di i
      have hC : 0 ≤ C := mul_nonneg hR (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCi i)) (hDi i))
      refine ⟨K, C, hC, fun t ht p => ?_⟩
      have hsm : ContDiff ℝ ∞ (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) :=
        contDiff_exp_ofReal_mul_I hψ.1 t
      have hsmG : ContDiff ℝ ∞ G := hG_tg.1
      have hsm_prod : ContDiff ℝ ∞ (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q) :=
        hsm.smul hsmG
      rw [← norm_iteratedFDeriv_fderiv, hfderiv_e t]
      have hconst :
          iteratedFDeriv ℝ m (fun q => t • (Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q)) p =
            t • iteratedFDeriv ℝ m (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q) p := by
        change iteratedFDeriv ℝ m
          (t • fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q) p = _
        exact iteratedFDeriv_const_smul_apply (hsm_prod.contDiffAt.of_le (by simp))
      rw [hconst, norm_smul, Real.norm_eq_abs]
      have hle := norm_iteratedFDeriv_smul_le hsm hsmG p (n := m) (by simp)
      have h1p : (1 : ℝ) ≤ 1 + ‖p‖ := le_add_of_nonneg_right (norm_nonneg p)
      have hsum_le :
          (∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) p‖ *
              ‖iteratedFDeriv ℝ (m - i) G p‖) ≤
            (∑ i : Fin (m + 1), (m.choose i.val : ℝ) * Ci i * Di i) * (1 + ‖p‖) ^ K := by
        rw [Finset.sum_range, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hb1 := hbi i t ht p
        have hb2 := hGi i (m - i.val) le_rfl p
        have hpow : (1 + ‖p‖) ^ (ki i + li i) ≤ (1 + ‖p‖) ^ K :=
          pow_le_pow_right₀ h1p (Finset.le_sup (f := fun j : Fin (m + 1) => ki j + li j)
            (Finset.mem_univ i))
        have hprod_le :
            ‖iteratedFDeriv ℝ i.val (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) p‖ *
              ‖iteratedFDeriv ℝ (m - i.val) G p‖ ≤
            Ci i * Di i * (1 + ‖p‖) ^ K := by
          calc _ ≤ (Ci i * (1 + ‖p‖) ^ ki i) * (Di i * (1 + ‖p‖) ^ li i) :=
                mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg (hCi i) (by positivity))
            _ = Ci i * Di i * (1 + ‖p‖) ^ (ki i + li i) := by rw [pow_add]; ring
            _ ≤ Ci i * Di i * (1 + ‖p‖) ^ K :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (hCi i) (hDi i))
        calc (m.choose i.val : ℝ) *
              ‖iteratedFDeriv ℝ i.val (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) p‖ *
              ‖iteratedFDeriv ℝ (m - i.val) G p‖
            = (m.choose i.val : ℝ) *
              (‖iteratedFDeriv ℝ i.val (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I)) p‖ *
                ‖iteratedFDeriv ℝ (m - i.val) G p‖) := by ring
          _ ≤ (m.choose i.val : ℝ) * (Ci i * Di i * (1 + ‖p‖) ^ K) :=
              mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
          _ = (m.choose i.val : ℝ) * Ci i * Di i * (1 + ‖p‖) ^ K := by ring
      calc |t| * ‖iteratedFDeriv ℝ m (fun q => Complex.exp ((t * ψ q : ℝ) * Complex.I) • G q) p‖
          ≤ R * ((∑ i : Fin (m + 1), (m.choose i.val : ℝ) * Ci i * Di i) * (1 + ‖p‖) ^ K) :=
            mul_le_mul ht (hle.trans hsum_le) (norm_nonneg _) hR
        _ = C * (1 + ‖p‖) ^ K := by simp only [C]; ring

private theorem exp_ofReal_mul_I_hasTemperateGrowth {ψ : PauliJordan.Momentum → ℝ}
    (hψ : ψ.HasTemperateGrowth) :
    Function.HasTemperateGrowth
      (fun q : PauliJordan.Momentum => Complex.exp ((ψ q : ℝ) * Complex.I)) := by
  have h1 : (fun q : PauliJordan.Momentum => Complex.exp ((ψ q : ℝ) * Complex.I)) =
      fun q => Complex.exp ((1 * ψ q : ℝ) * Complex.I) := by
    funext q; rw [one_mul]
  rw [h1]
  refine ⟨contDiff_exp_ofReal_mul_I hψ.1 1, fun n => ?_⟩
  obtain ⟨k, C, _, hb⟩ := norm_iteratedFDeriv_exp_ofReal_mul_I_uniform hψ 1 zero_le_one n
  exact ⟨k, C, hb 1 (by norm_num)⟩

private theorem shellMap_expansion_aux (m : ℝ) (hm : 0 < m) (Λ : RestrictedLorentzGroup)
    (p : PauliJordan.Momentum) :
    MassShellLorentz.shellMap m Λ p =
      (Matrix.toEuclideanLin (Λ.val.submatrix Fin.succ Fin.succ)).toContinuousLinearMap p +
      onShellEnergy m hm p • WithLp.toLp 2 (fun i : Fin 3 => Λ.val i.succ 0) := by
  ext i
  change (∑ j : Fin 4, Λ.val i.succ j * MassShellLorentz.shell m p j) =
    (∑ j : Fin 3, Λ.val i.succ j.succ * p j) + onShellEnergy m hm p * Λ.val i.succ 0
  rw [Fin.sum_univ_succ]
  simp only [MassShellLorentz.shell_zero, MassShellLorentz.shell_succ]
  change Λ.val i.succ 0 * onShellEnergy m hm p + _ = _
  ring

private theorem shellMap_neg_hasTemperateGrowth (m : ℝ) (hm : 0 < m)
    (Λ : RestrictedLorentzGroup) :
    Function.HasTemperateGrowth
      (fun q : PauliJordan.Momentum => MassShellLorentz.shellMap m Λ (-q)) := by
  let L : PauliJordan.Momentum →L[ℝ] PauliJordan.Momentum :=
    (Matrix.toEuclideanLin (Λ.val.submatrix Fin.succ Fin.succ)).toContinuousLinearMap
  let v : PauliJordan.Momentum := WithLp.toLp 2 (fun i : Fin 3 => Λ.val i.succ 0)
  have htg : Function.HasTemperateGrowth (MassShellLorentz.shellMap m Λ) := by
    have hfun : MassShellLorentz.shellMap m Λ = fun p => L p + onShellEnergy m hm p • v :=
      funext (shellMap_expansion_aux m hm Λ)
    rw [hfun]
    exact L.hasTemperateGrowth.add ((onShellEnergy_hasTemperateGrowth m hm).smul (.const v))
  exact htg.comp (-(ContinuousLinearMap.id ℝ PauliJordan.Momentum)).hasTemperateGrowth

private theorem shellMap_neg_polynomialBound (m : ℝ) (hm : 0 < m) (Λ : RestrictedLorentzGroup) :
    ∃ (k : ℕ) (C : ℝ), ∀ q : PauliJordan.Momentum,
      ‖q‖ ≤ C * (1 + ‖MassShellLorentz.shellMap m Λ (-q)‖) ^ k := by
  let L : PauliJordan.Momentum →L[ℝ] PauliJordan.Momentum :=
    (Matrix.toEuclideanLin ((Λ⁻¹).val.submatrix Fin.succ Fin.succ)).toContinuousLinearMap
  let v : PauliJordan.Momentum := WithLp.toLp 2 (fun i : Fin 3 => (Λ⁻¹).val i.succ 0)
  refine ⟨1, ‖L‖ + (1 + m) * ‖v‖, fun q => ?_⟩
  set u : PauliJordan.Momentum := MassShellLorentz.shellMap m Λ (-q)
  have hinv : MassShellLorentz.shellMap m Λ⁻¹ u = -q :=
    MassShellLorentz.shellMap_inv m hm Λ (-q)
  have hω : onShellEnergy m hm u ≤ ‖u‖ + m := by
    have hsq := onShellEnergy_sq m hm u
    have hpos := onShellEnergy_pos m hm u
    nlinarith [norm_nonneg u, hm]
  have hnorm : ‖q‖ = ‖L u + onShellEnergy m hm u • v‖ := by
    rw [← norm_neg q, ← hinv, shellMap_expansion_aux m hm Λ⁻¹ u]
  rw [hnorm, pow_one]
  calc ‖L u + onShellEnergy m hm u • v‖
      ≤ ‖L u‖ + ‖onShellEnergy m hm u • v‖ := norm_add_le _ _
    _ ≤ ‖L‖ * ‖u‖ + onShellEnergy m hm u * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (onShellEnergy_pos m hm u).le]
        exact add_le_add (L.le_opNorm u) le_rfl
    _ ≤ ‖L‖ * ‖u‖ + (‖u‖ + m) * ‖v‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hω (norm_nonneg v))
    _ ≤ (‖L‖ + (1 + m) * ‖v‖) * (1 + ‖u‖) := by
        nlinarith [norm_nonneg L, norm_nonneg u, norm_nonneg v, hm,
          mul_nonneg hm.le (mul_nonneg (norm_nonneg v) (norm_nonneg u))]

private theorem multilinear_opNorm_le_sum_basis {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => MinkowskiSpace) ℂ) :
    ‖M‖ ≤ ∑ σ : Fin n → Fin 4, ‖M (fun j => Pi.single (σ j) (1 : ℝ))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv_sum : v = fun j => ∑ a : Fin 4, v j a • (Pi.single a (1 : ℝ) : MinkowskiSpace) := by
    funext j i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hexp : M v = ∑ σ : Fin n → Fin 4,
      (∏ j : Fin n, v j (σ j)) • M (fun j => Pi.single (σ j) (1 : ℝ)) := by
    conv_lhs => rw [hv_sum]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [M.map_smul_univ]
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm (‖M _‖)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.abs_prod]
  gcongr with j _
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (v j) (σ j)

private theorem hasTemperateGrowth_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → PauliJordan.Momentum → ℂ)
    (hf : ∀ i ∈ s, (f i).HasTemperateGrowth) :
    (fun q : PauliJordan.Momentum => ∏ i ∈ s, f i q).HasTemperateGrowth := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty] using Function.HasTemperateGrowth.const (1 : ℂ)
  | insert a s ha ih =>
    have hfun : (fun q => ∏ i ∈ insert a s, f i q) = fun q => f a q * ∏ i ∈ s, f i q :=
      funext fun q => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem uniform_timePhase_fourierInv_bound (m : ℝ) (hm : 0 < m)
    (B : SchwartzMap PauliJordan.Momentum ℂ) (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
      (1 + ‖x‖) ^ k *
        ‖(FourierTransform.fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ)
          (SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) B)) x‖ ≤ C := by
  have hψ : Function.HasTemperateGrowth
      (fun p : PauliJordan.Momentum => 2 * Real.pi * onShellEnergy m hm p) :=
    (Function.HasTemperateGrowth.const (2 * Real.pi)).mul (onShellEnergy_hasTemperateGrowth m hm)
  have htp_eq (t : ℝ) : PauliJordan.timePhase m hm t =
      fun q => Complex.exp ((t * (2 * Real.pi * onShellEnergy m hm q) : ℝ) * Complex.I) := by
    funext q
    unfold PauliJordan.timePhase
    congr 2
    ring
  have htp_tg (t : ℝ) : Function.HasTemperateGrowth (PauliJordan.timePhase m hm t) := by
    rw [htp_eq t]
    have hscaled : Function.HasTemperateGrowth
        (fun q : PauliJordan.Momentum => t * (2 * Real.pi * onShellEnergy m hm q)) :=
      (Function.HasTemperateGrowth.const t).mul hψ
    exact exp_ofReal_mul_I_hasTemperateGrowth hscaled
  let F_CLM : SchwartzMap PauliJordan.Momentum ℂ →L[ℝ] SchwartzMap PauliJordan.Momentum ℂ :=
    (FourierTransform.fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ)).restrictScalars ℝ
  let q_sup : Seminorm ℝ (SchwartzMap PauliJordan.Momentum ℂ) :=
    ((Finset.Iic (k, 0)).sup
      (schwartzSeminormFamily ℝ PauliJordan.Momentum ℂ)).comp F_CLM.toLinearMap
  have hq_cont : Continuous q_sup := by
    have hsup_cont : Continuous (((Finset.Iic (k, 0)).sup
        (schwartzSeminormFamily ℝ PauliJordan.Momentum ℂ) :
        Seminorm ℝ (SchwartzMap PauliJordan.Momentum ℂ))) :=
      (schwartz_withSeminorms ℝ PauliJordan.Momentum ℂ).continuous_finsetSup_seminorm _
    exact hsup_cont.comp F_CLM.continuous
  obtain ⟨s, C₀, _, hC₀⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ PauliJordan.Momentum ℂ) q_sup hq_cont
  have hpair_bound (rl : ℕ × ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), |t| ≤ R →
        SchwartzMap.seminorm ℝ rl.1 rl.2
          (SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) B) ≤ M := by
    rcases rl with ⟨r, l⟩
    choose di Ci hCi hbi using fun i : Fin (l + 1) =>
      norm_iteratedFDeriv_exp_ofReal_mul_I_uniform hψ R hR i.val
    let M : ℝ := ∑ i : Fin (l + 1),
      (l.choose i.val : ℝ) * Ci i * (2 ^ (r + di i) *
        (Finset.Iic (r + di i, l - i.val)).sup
          (fun p => SchwartzMap.seminorm ℝ p.1 p.2) B)
    have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCi i))
        (mul_nonneg (by positivity) (apply_nonneg _ _))
    refine ⟨M, hM, fun t ht => ?_⟩
    refine SchwartzMap.seminorm_le_bound ℝ r l _ hM fun p => ?_
    have hfun : (⇑(SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) B) :
        PauliJordan.Momentum → ℂ) = fun q => PauliJordan.timePhase m hm t q * B q := by
      funext q
      exact SchwartzMap.smulLeftCLM_apply_apply (htp_tg t) B q
    rw [hfun]
    have hle := norm_iteratedFDeriv_mul_le (htp_tg t).1 (B.smooth ⊤) p (n := l) (by simp)
    calc ‖p‖ ^ r * ‖iteratedFDeriv ℝ l (fun q => PauliJordan.timePhase m hm t q * B q) p‖
        ≤ ‖p‖ ^ r * ∑ i ∈ Finset.range (l + 1),
            (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (PauliJordan.timePhase m hm t) p‖ *
              ‖iteratedFDeriv ℝ (l - i) B p‖ :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg p) r)
      _ = ∑ i : Fin (l + 1),
            (l.choose i.val : ℝ) *
              ‖iteratedFDeriv ℝ i.val (PauliJordan.timePhase m hm t) p‖ *
              (‖p‖ ^ r * ‖iteratedFDeriv ℝ (l - i.val) B p‖) := by
          rw [Finset.mul_sum, Finset.sum_range]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ M := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb_tp : ‖iteratedFDeriv ℝ i.val (PauliJordan.timePhase m hm t) p‖ ≤
              Ci i * (1 + ‖p‖) ^ di i := by
            rw [htp_eq t]
            exact hbi i t ht p
          have hpr : ‖p‖ ^ r ≤ (1 + ‖p‖) ^ r :=
            pow_le_pow_left₀ (norm_nonneg p) (le_add_of_nonneg_left zero_le_one) r
          have hB_bound :=
            SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
              (m := (r + di i, l - i.val)) (k := r + di i) (n := l - i.val)
              le_rfl le_rfl B p
          calc (l.choose i.val : ℝ) *
                ‖iteratedFDeriv ℝ i.val (PauliJordan.timePhase m hm t) p‖ *
                (‖p‖ ^ r * ‖iteratedFDeriv ℝ (l - i.val) B p‖)
              ≤ (l.choose i.val : ℝ) * (Ci i * (1 + ‖p‖) ^ di i) *
                  ((1 + ‖p‖) ^ r * ‖iteratedFDeriv ℝ (l - i.val) B p‖) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hb_tp (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_right hpr (norm_nonneg _))
                  (mul_nonneg (pow_nonneg (norm_nonneg p) r) (norm_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCi i) (by positivity)))
            _ = (l.choose i.val : ℝ) * Ci i *
                  ((1 + ‖p‖) ^ (r + di i) * ‖iteratedFDeriv ℝ (l - i.val) B p‖) := by
                rw [pow_add]; ring
            _ ≤ (l.choose i.val : ℝ) * Ci i *
                  (2 ^ (r + di i) * (Finset.Iic (r + di i, l - i.val)).sup
                    (fun q => SchwartzMap.seminorm ℝ q.1 q.2) B) :=
                mul_le_mul_of_nonneg_left hB_bound
                  (mul_nonneg (Nat.cast_nonneg _) (hCi i))
  choose Mfun hMfun_nn hMfun using hpair_bound
  let Bsum : ℝ := ∑ rl ∈ s, Mfun rl
  have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun rl _ => hMfun_nn rl
  refine ⟨2 ^ k * (C₀ * Bsum), mul_nonneg (by positivity) (mul_nonneg C₀.coe_nonneg hBsum),
    fun t ht x => ?_⟩
  let g_t := SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) B
  have hsup_le : (s.sup (schwartzSeminormFamily ℝ PauliJordan.Momentum ℂ)) g_t ≤ Bsum := by
    refine Seminorm.finset_sup_apply_le hBsum fun rl hrl => ?_
    exact (hMfun rl t ht).trans (Finset.single_le_sum (fun p _ => hMfun_nn p) hrl)
  have hF_le : ((Finset.Iic (k, 0)).sup
      (schwartzSeminormFamily ℝ PauliJordan.Momentum ℂ)) (F_CLM g_t) ≤ C₀ * Bsum :=
    (hC₀ g_t).trans (mul_le_mul_of_nonneg_left hsup_le C₀.coe_nonneg)
  have hpt := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl (F_CLM g_t) x
  rw [norm_iteratedFDeriv_zero] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_left hF_le (by positivity))

private theorem momentum_coord_hasTemperateGrowth (i : Fin 3) :
    Function.HasTemperateGrowth (fun q : PauliJordan.Momentum => q i) := by
  have hfun : (fun q : PauliJordan.Momentum => q i) =
      fun q => inner ℝ q (EuclideanSpace.single i (1 : ℝ)) := by
    funext q
    simpa only [one_mul, conj_trivial] using
      (EuclideanSpace.inner_single_right i (1 : ℝ) q).symm
  rw [hfun]
  exact Function.hasTemperateGrowth_inner_left _

private theorem pauliJordan_poincare_fourier_repr
    (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) (g : PoincareGroup) :
    ∃ A : SchwartzMap PauliJordan.Momentum ℂ, ∀ z : MinkowskiSpace,
      PauliJordan.classicalFourier m hm h (minkowskiToClassical (poincarePoint g z)) =
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * (z 0 * onShellEnergy m hm q +
            inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => z i.succ)) q) : ℝ) * Complex.I) * A q := by
  let w : MinkowskiSpace := g.2.val.transpose *ᵥ (minkowskiMetric *ᵥ g.1)
  let ψ_trans : PauliJordan.Momentum → ℝ := fun q =>
    2 * Real.pi * (-(w 0 * onShellEnergy m hm q) + w 1 * q 0 + w 2 * q 1 + w 3 * q 2)
  have hψ_trans_tg : ψ_trans.HasTemperateGrowth := by
    have hfun : ψ_trans = fun q =>
        2 * Real.pi * ((-w 0) * onShellEnergy m hm q + w 1 * q 0 + w 2 * q 1 + w 3 * q 2) := by
      funext q
      simp only [ψ_trans]
      ring
    rw [hfun]
    exact (Function.HasTemperateGrowth.const (2 * Real.pi)).mul
      (((((Function.HasTemperateGrowth.const (-w 0)).mul
            (onShellEnergy_hasTemperateGrowth m hm)).add
          ((Function.HasTemperateGrowth.const (w 1)).mul
            (momentum_coord_hasTemperateGrowth 0))).add
        ((Function.HasTemperateGrowth.const (w 2)).mul
          (momentum_coord_hasTemperateGrowth 1))).add
      ((Function.HasTemperateGrowth.const (w 3)).mul (momentum_coord_hasTemperateGrowth 2)))
  let A₀ : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.compCLM ℂ (shellMap_neg_hasTemperateGrowth m hm g.2)
      (shellMap_neg_polynomialBound m hm g.2) (PauliJordan.spatialInverseFourier h)
  let A₁ : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ
      (fun q => Complex.exp ((ψ_trans q : ℝ) * Complex.I)) A₀
  have hdens_tg :
      Function.HasTemperateGrowth
        (fun q : PauliJordan.Momentum => ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ)) := by
    have hfun : (fun q : PauliJordan.Momentum => ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ)) =
        fun q => Complex.ofRealCLM ((1 / 2 : ℝ) * onShellEnergyInv m hm q) := by
      funext q
      simp only [Complex.ofRealCLM_apply, onShellEnergyInv]
      congr 1
      ring
    rw [hfun]
    exact Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul
        (onShellEnergy_inv_hasTemperateGrowth m hm))
  let A : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ
      (fun q => ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ)) A₁
  have hA_apply (q : PauliJordan.Momentum) :
      A q = ((1 / (2 * onShellEnergy m hm q) : ℝ) : ℂ) *
        (Complex.exp ((ψ_trans q : ℝ) * Complex.I) *
          PauliJordan.spatialInverseFourier h (MassShellLorentz.shellMap m g.2 (-q))) := by
    rw [show A q = _ from SchwartzMap.smulLeftCLM_apply_apply hdens_tg A₁ q]
    rw [show A₁ q = _ from SchwartzMap.smulLeftCLM_apply_apply
      (exp_ofReal_mul_I_hasTemperateGrowth hψ_trans_tg) A₀ q]
    rfl
  have hphase_trans (q : PauliJordan.Momentum) :
      -(dotProduct g.1
          (minkowskiMetric *ᵥ (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q))))) =
        -(w 0 * onShellEnergy m hm q) + w 1 * q 0 + w 2 * q 1 + w 3 * q 2 := by
    have hdot : dotProduct g.1
        (minkowskiMetric *ᵥ (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q)))) =
        dotProduct w (WithLp.ofLp (MassShellLorentz.shell m (-q))) := by
      have hsym_eta : minkowskiMetricᵀ = minkowskiMetric := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric]
      have hηg : g.1 ᵥ* minkowskiMetric = minkowskiMetric *ᵥ g.1 := by
        rw [← Matrix.vecMul_transpose, hsym_eta]
      have hvm : (minkowskiMetric *ᵥ g.1) ᵥ* g.2.val =
          g.2.valᵀ *ᵥ (minkowskiMetric *ᵥ g.1) := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      calc dotProduct g.1
            (minkowskiMetric *ᵥ (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q))))
          = (g.1 ᵥ* minkowskiMetric) ⬝ᵥ
              (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q))) :=
            Matrix.dotProduct_mulVec g.1 minkowskiMetric _
        _ = (minkowskiMetric *ᵥ g.1) ⬝ᵥ
              (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q))) := by
            rw [hηg]
        _ = ((minkowskiMetric *ᵥ g.1) ᵥ* g.2.val) ⬝ᵥ
              WithLp.ofLp (MassShellLorentz.shell m (-q)) :=
            Matrix.dotProduct_mulVec _ g.2.val _
        _ = (g.2.valᵀ *ᵥ (minkowskiMetric *ᵥ g.1)) ⬝ᵥ
              WithLp.ofLp (MassShellLorentz.shell m (-q)) := by
            rw [hvm]
    rw [hdot]
    have hωneg : MassShellLorentz.energy m (-q) = onShellEnergy m hm q := by
      simp [MassShellLorentz.energy, onShellEnergy]
    simp only [dotProduct, Fin.sum_univ_four, MassShellLorentz.shell, WithLp.ofLp_toLp,
      Fin.cons]
    change -(w 0 * MassShellLorentz.energy m (-q) + w 1 * (-q) 0 + w 2 * (-q) 1 + w 3 * (-q) 2) = _
    rw [hωneg]
    simp only [PiLp.neg_apply]
    ring
  refine ⟨A, fun z => ?_⟩
  let y : MinkowskiSpace := poincarePoint g z
  have hstep0 :
      PauliJordan.classicalFourier m hm h (minkowskiToClassical y) =
        ∫ p : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi *
            (y 0 * onShellEnergy m hm p +
              inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => y i.succ)) p) : ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h (-p) ∂massShellMeasure m hm := by
    change PauliJordan.classicalFourier m hm h (y 0, WithLp.toLp 2 (fun i => y i.succ)) = _
    rw [PauliJordan.classicalFourier_apply]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [PauliJordan.timePhase, Real.fourierChar_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hneg1 :
      PauliJordan.classicalFourier m hm h (minkowskiToClassical y) =
        ∫ p : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi *
            (-(dotProduct y (minkowskiMetric *ᵥ WithLp.ofLp (MassShellLorentz.shell m p)))) : ℝ) *
              Complex.I) *
            PauliJordan.spatialInverseFourier h p ∂massShellMeasure m hm := by
    rw [hstep0, PauliJordan.integral_massShell_eq_density,
      PauliJordan.integral_massShell_eq_density]
    rw [← integral_neg_eq_self _ (volume : Measure PauliJordan.Momentum)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hωn : onShellEnergy m hm (-p) = onShellEnergy m hm p := by simp [onShellEnergy]
    have hdot : y 0 * onShellEnergy m hm (-p) +
        inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => y i.succ)) (-p) =
        -(dotProduct y (minkowskiMetric *ᵥ WithLp.ofLp (MassShellLorentz.shell m p))) := by
      rw [hωn, inner_neg_right, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply,
        Fin.sum_univ_four, MassShellLorentz.shell, WithLp.ofLp_toLp, Fin.cons,
        RCLike.inner_apply, conj_trivial]
      simp (config := { decide := true }) only [Fin.isValue, ite_true, ite_false]
      change y 0 * onShellEnergy m hm p + -(p 0 * y 1 + p 1 * y 2 + p 2 * y 3) =
        -(y 0 * (-1 * onShellEnergy m hm p + 0 * p 0 + 0 * p 1 + 0 * p 2) +
          y 1 * (0 * onShellEnergy m hm p + 1 * p 0 + 0 * p 1 + 0 * p 2) +
          y 2 * (0 * onShellEnergy m hm p + 0 * p 0 + 1 * p 1 + 0 * p 2) +
          y 3 * (0 * onShellEnergy m hm p + 0 * p 0 + 0 * p 1 + 1 * p 2))
      ring
    dsimp only
    rw [hdot, hωn, neg_neg]
  have hlor :
      PauliJordan.classicalFourier m hm h (minkowskiToClassical y) =
        ∫ p : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi *
            (-(dotProduct y (minkowskiMetric *ᵥ
                WithLp.ofLp (MassShellLorentz.shell m (MassShellLorentz.shellMap m g.2 p))))) :
              ℝ) * Complex.I) *
            PauliJordan.spatialInverseFourier h (MassShellLorentz.shellMap m g.2 p)
            ∂massShellMeasure m hm := by
    rw [hneg1]
    exact ((MassShellLorentz.measurePreserving_shellMap m hm g.2).integral_comp
      (MassShellLorentz.shellHomeomorph m hm g.2).measurableEmbedding _).symm
  rw [hlor, PauliJordan.integral_massShell_eq_density]
  rw [← integral_neg_eq_self _ (volume : Measure PauliJordan.Momentum)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hωn : onShellEnergy m hm (-q) = onShellEnergy m hm q := by simp [onShellEnergy]
  have hshell : WithLp.ofLp (MassShellLorentz.shell m (MassShellLorentz.shellMap m g.2 (-q))) =
      g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q)) := by
    rw [MassShellLorentz.shell_shellMap m hm g.2 (-q)]
    rfl
  have hpair :
      -(dotProduct y (minkowskiMetric *ᵥ
          WithLp.ofLp (MassShellLorentz.shell m (MassShellLorentz.shellMap m g.2 (-q))))) =
        (z 0 * onShellEnergy m hm q +
          inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => z i.succ)) q) +
        (-(dotProduct g.1 (minkowskiMetric *ᵥ
          (g.2.val *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q)))))) := by
    rw [hshell]
    have hy_exp : y = g.2.val *ᵥ z + g.1 := rfl
    rw [hy_exp, add_dotProduct, MassShellLorentz.preserves_metric_pair g.2]
    have hzp : -(dotProduct z (minkowskiMetric *ᵥ WithLp.ofLp (MassShellLorentz.shell m (-q)))) =
        z 0 * onShellEnergy m hm q + inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => z i.succ)) q := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [dotProduct, Matrix.mulVec, minkowskiMetric, Matrix.diagonal_apply,
        Fin.sum_univ_four, MassShellLorentz.shell, WithLp.ofLp_toLp, Fin.cons,
        RCLike.inner_apply, conj_trivial]
      simp (config := { decide := true }) only [Fin.isValue, ite_true, ite_false]
      have hωe : MassShellLorentz.energy m (-q) = onShellEnergy m hm q := by
        simp [MassShellLorentz.energy, onShellEnergy]
      change -(z 0 * (-1 * MassShellLorentz.energy m (-q) +
            0 * (-q) 0 + 0 * (-q) 1 + 0 * (-q) 2) +
          z 1 * (0 * MassShellLorentz.energy m (-q) + 1 * (-q) 0 + 0 * (-q) 1 + 0 * (-q) 2) +
          z 2 * (0 * MassShellLorentz.energy m (-q) + 0 * (-q) 0 + 1 * (-q) 1 + 0 * (-q) 2) +
          z 3 * (0 * MassShellLorentz.energy m (-q) + 0 * (-q) 0 + 0 * (-q) 1 + 1 * (-q) 2)) =
        z 0 * onShellEnergy m hm q + (q 0 * z 1 + q 1 * z 2 + q 2 * z 3)
      rw [hωe]
      simp only [PiLp.neg_apply]
      ring
    linarith
  dsimp only
  rw [hωn, hpair, hphase_trans q, hA_apply q]
  simp only [Complex.real_smul, ψ_trans]
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem pauliJordanField_poincare_schwartzSlices
    (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) (g : PoincareGroup) :
    HasLocallyUniformSchwartzSlices (pullbackScalar g (pauliJordanField m hm h)) := by
  let F : MinkowskiSpace → ℂ := fun z =>
    PauliJordan.classicalFourier m hm h (minkowskiToClassical (poincarePoint g z))
  have hφ_eq : pullbackScalar g (pauliJordanField m hm h) = ((2 : ℝ) • Complex.imCLM) ∘ F := by
    funext z
    rfl
  obtain ⟨A, hF_repr⟩ := pauliJordan_poincare_fourier_repr m hm h g
  let L₄ : PauliJordan.ClassicalParameter →L[ℝ] MinkowskiSpace →L[ℝ] ℝ :=
    (PauliJordan.classicalPairing.flip.comp minkowskiToClassical.toContinuousLinearMap).flip
  let μ₄ : Measure PauliJordan.ClassicalParameter :=
    Measure.map (PauliJordan.classicalShell m hm) volume
  let amp : PauliJordan.ClassicalParameter → ℂ := fun p => A p.2
  have hamp_cont : Continuous amp := A.continuous.comp continuous_snd
  have hmoment (n : ℕ) : Integrable (fun p => ‖p‖ ^ n * ‖amp p‖) μ₄ := by
    have hωn_tg :
        Function.HasTemperateGrowth
          (fun q : PauliJordan.Momentum => (onShellEnergy m hm q : ℂ) ^ n) :=
      (Complex.ofRealCLM.hasTemperateGrowth.comp (onShellEnergy_hasTemperateGrowth m hm)).pow n
    have hi : Integrable (fun q : PauliJordan.Momentum =>
        ‖(SchwartzMap.smulLeftCLM ℂ
          (fun q : PauliJordan.Momentum => (onShellEnergy m hm q : ℂ) ^ n) A) q‖) volume :=
      ((SchwartzMap.smulLeftCLM ℂ
        (fun q : PauliJordan.Momentum => (onShellEnergy m hm q : ℂ) ^ n) A).integrable).norm
    refine (integrable_map_measure
      ((continuous_norm.pow n).mul hamp_cont.norm).aestronglyMeasurable
      (PauliJordan.continuous_classicalShell m hm).aemeasurable).2 ?_
    refine hi.congr (ae_of_all _ fun q => ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
    rw [PauliJordan.norm_classicalShell]
    simp only [amp, PauliJordan.classicalShell,
      SchwartzMap.smulLeftCLM_apply_apply hωn_tg, norm_smul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (onShellEnergy_pos m hm q)]
  have hF_vf : F = VectorFourier.fourierIntegral Real.fourierChar μ₄ L₄.toLinearMap₁₂ amp := by
    funext z
    change PauliJordan.classicalFourier m hm h (minkowskiToClassical (poincarePoint g z)) = _
    rw [hF_repr z]
    unfold VectorFourier.fourierIntegral
    rw [integral_map (PauliJordan.continuous_classicalShell m hm).aemeasurable]
    · refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply, L₄,
        PauliJordan.classicalShell, amp, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      congr 2
      change (↑(2 * Real.pi * (z 0 * onShellEnergy m hm q +
          inner ℝ (WithLp.toLp 2 (fun i : Fin 3 => z i.succ)) q)) : ℂ) * Complex.I =
        (↑(2 * Real.pi * -(-(onShellEnergy m hm q * z 0 +
          inner ℝ q (WithLp.toLp 2 (fun i : Fin 3 => z i.succ))))) : ℂ) * Complex.I
      rw [neg_neg, real_inner_comm q]
      push_cast
      ring
    · exact ((Real.continuous_fourierChar.comp
        ((L₄.flip z).continuous.neg)).smul hamp_cont).aestronglyMeasurable
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [hF_vf]
    exact VectorFourier.contDiff_fourierIntegral L₄ (fun n _ => hmoment n)
  have hφ_smooth : ContDiff ℝ ∞ (pullbackScalar g (pauliJordanField m hm h)) := by
    rw [hφ_eq]
    exact ((2 : ℝ) • Complex.imCLM).contDiff.comp hF_smooth
  refine ⟨hφ_smooth, fun R hR k n => ?_⟩
  let fac (a : Fin 4) (q : PauliJordan.Momentum) : ℂ :=
    -(2 * (Real.pi : ℂ) * Complex.I) * (L₄ (PauliJordan.classicalShell m hm q) (Pi.single a 1) : ℂ)
  have hfac_tg (a : Fin 4) : (fac a).HasTemperateGrowth := by
    refine (Function.HasTemperateGrowth.const (-(2 * (Real.pi : ℂ) * Complex.I))).mul ?_
    refine Complex.ofRealCLM.hasTemperateGrowth.comp ?_
    fin_cases a
    · change Function.HasTemperateGrowth
          (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (0 : Fin 4) (1 : ℝ)))
      have hfun :
          (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (0 : Fin 4) (1 : ℝ))) =
          fun q => -(onShellEnergy m hm q) := by
        funext q
        change PauliJordan.classicalPairing (PauliJordan.classicalShell m hm q)
          (minkowskiToClassical (Pi.single (0 : Fin 4) (1 : ℝ))) = -(onShellEnergy m hm q)
        rw [minkowskiToClassical_single_zero]
        simp [PauliJordan.classicalPairing_apply, PauliJordan.classicalShell,
          PauliJordan.timeDirection]
      rw [hfun]
      exact (onShellEnergy_hasTemperateGrowth m hm).neg
    · change Function.HasTemperateGrowth
          (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (1 : Fin 4) (1 : ℝ)))
      have hfun : (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (1 : Fin 4) 1)) =
          fun q => -(q 0) := by
        funext q
        change PauliJordan.classicalPairing (PauliJordan.classicalShell m hm q)
          (minkowskiToClassical (Pi.single (0 : Fin 3).succ (1 : ℝ))) = -(q 0)
        rw [minkowskiToClassical_single_succ 0]
        simp only [PauliJordan.classicalPairing_apply, PauliJordan.classicalShell,
          PauliJordan.spaceDirection, mul_zero, zero_add]
        congr 1
        simpa only [one_mul, conj_trivial] using
          EuclideanSpace.inner_single_right (0 : Fin 3) (1 : ℝ) q
      rw [hfun]
      exact (momentum_coord_hasTemperateGrowth 0).neg
    · change Function.HasTemperateGrowth
          (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (2 : Fin 4) (1 : ℝ)))
      have hfun : (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (2 : Fin 4) 1)) =
          fun q => -(q 1) := by
        funext q
        change PauliJordan.classicalPairing (PauliJordan.classicalShell m hm q)
          (minkowskiToClassical (Pi.single (1 : Fin 3).succ (1 : ℝ))) = -(q 1)
        rw [minkowskiToClassical_single_succ 1]
        simp only [PauliJordan.classicalPairing_apply, PauliJordan.classicalShell,
          PauliJordan.spaceDirection, mul_zero, zero_add]
        congr 1
        simpa only [one_mul, conj_trivial] using
          EuclideanSpace.inner_single_right (1 : Fin 3) (1 : ℝ) q
      rw [hfun]
      exact (momentum_coord_hasTemperateGrowth 1).neg
    · change Function.HasTemperateGrowth
          (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (3 : Fin 4) (1 : ℝ)))
      have hfun : (fun q => L₄ (PauliJordan.classicalShell m hm q) (Pi.single (3 : Fin 4) 1)) =
          fun q => -(q 2) := by
        funext q
        change PauliJordan.classicalPairing (PauliJordan.classicalShell m hm q)
          (minkowskiToClassical (Pi.single (2 : Fin 3).succ (1 : ℝ))) = -(q 2)
        rw [minkowskiToClassical_single_succ 2]
        simp only [PauliJordan.classicalPairing_apply, PauliJordan.classicalShell,
          PauliJordan.spaceDirection, mul_zero, zero_add]
        congr 1
        simpa only [one_mul, conj_trivial] using
          EuclideanSpace.inner_single_right (2 : Fin 3) (1 : ℝ) q
      rw [hfun]
      exact (momentum_coord_hasTemperateGrowth 2).neg
  let B (σ : Fin n → Fin 4) : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.smulLeftCLM ℂ (fun q => ∏ j : Fin n, fac (σ j) q) A
  have hB_eval (σ : Fin n → Fin 4) (t : ℝ) (x : Fin 3 → ℝ) :
      iteratedFDeriv ℝ n F (slicePoint t x) (fun j => Pi.single (σ j) (1 : ℝ)) =
        (FourierTransform.fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ)
          (SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) (B σ)))
            (WithLp.toLp 2 x) := by
    have hprod_tg : Function.HasTemperateGrowth (fun q => ∏ j : Fin n, fac (σ j) q) :=
      hasTemperateGrowth_finset_prod Finset.univ (fun j => fac (σ j)) fun j _ => hfac_tg (σ j)
    have htp_tg : Function.HasTemperateGrowth (PauliJordan.timePhase m hm t) := by
      have hψ : Function.HasTemperateGrowth (fun q : PauliJordan.Momentum =>
          t * (2 * Real.pi * onShellEnergy m hm q)) :=
        (Function.HasTemperateGrowth.const t).mul
          ((Function.HasTemperateGrowth.const (2 * Real.pi)).mul
            (onShellEnergy_hasTemperateGrowth m hm))
      have hfun : PauliJordan.timePhase m hm t =
          fun q => Complex.exp ((t * (2 * Real.pi * onShellEnergy m hm q) : ℝ) * Complex.I) := by
        funext q; unfold PauliJordan.timePhase; congr 2; ring
      rw [hfun]
      exact exp_ofReal_mul_I_hasTemperateGrowth hψ
    rw [hF_vf, VectorFourier.iteratedFDeriv_fourierIntegral L₄ (N := ⊤)
      (fun r _ => hmoment r) hamp_cont.aestronglyMeasurable (by simp)]
    rw [Real.fourierIntegral_continuousMultilinearMap_apply'
      (VectorFourier.integrable_fourierPowSMulRight L₄ (hmoment n) hamp_cont.aestronglyMeasurable)]
    unfold VectorFourier.fourierIntegral
    rw [integral_map (PauliJordan.continuous_classicalShell m hm).aemeasurable]
    · change _ = FourierTransform.fourierInv
        (SchwartzMap.smulLeftCLM ℂ (PauliJordan.timePhase m hm t) (B σ)) (WithLp.toLp 2 x)
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply htp_tg]
      dsimp only [B]
      rw [SchwartzMap.smulLeftCLM_apply_apply hprod_tg]
      simp only [VectorFourier.fourierPowSMulRight_apply, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply, Complex.real_smul, amp, PauliJordan.classicalShell,
        fac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change Complex.exp ((2 * Real.pi *
          -(L₄ (onShellEnergy m hm q, q) (slicePoint t x)) : ℝ) * Complex.I) * _ = _
      have hexp :
          Complex.exp ((2 * Real.pi *
              -(L₄ (onShellEnergy m hm q, q) (slicePoint t x)) : ℝ) * Complex.I) =
            Complex.exp ((2 * Real.pi * inner ℝ q (WithLp.toLp 2 x) : ℝ) * Complex.I) *
              PauliJordan.timePhase m hm t q := by
        rw [PauliJordan.timePhase, ← Complex.exp_add]
        congr 2
        change (↑(2 * Real.pi * -(-(onShellEnergy m hm q * t +
            inner ℝ q (WithLp.toLp 2 x)))) : ℂ) * Complex.I = _
        rw [neg_neg]
        push_cast
        ring
      rw [hexp]
      simp only [Complex.ofReal_prod]
      ring
    · have hmeas_fun :
          (fun p : PauliJordan.ClassicalParameter =>
            Real.fourierChar (-(L₄.toLinearMap₁₂ p (slicePoint t x))) •
              VectorFourier.fourierPowSMulRight L₄ amp p n
                (fun j => Pi.single (σ j) (1 : ℝ))) =
            fun p =>
              (Real.fourierChar (-(L₄ p (slicePoint t x))) : ℂ) *
                ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ n *
                  ((∏ j : Fin n, (L₄ p (Pi.single (σ j) (1 : ℝ)) : ℂ)) * amp p)) := by
        funext p
        simp only [VectorFourier.fourierPowSMulRight_apply, Circle.smul_def, smul_eq_mul,
          Complex.real_smul, Complex.ofReal_prod]
        rfl
      rw [hmeas_fun]
      refine ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        ((L₄.flip (slicePoint t x)).continuous.neg))).mul
        (continuous_const.mul ((continuous_finsetProd Finset.univ fun j _ =>
          Complex.continuous_ofReal.comp
            (L₄.flip (Pi.single (σ j) (1 : ℝ))).continuous).mul hamp_cont))).aestronglyMeasurable
  choose Cσ hCσ_nn hCσ using fun σ : Fin n → Fin 4 =>
    uniform_timePhase_fourierInv_bound m hm (B σ) R hR k
  let Ctot : ℝ := ‖(2 : ℝ) • Complex.imCLM‖ * ∑ σ : Fin n → Fin 4, Cσ σ
  have hCtot : 0 ≤ Ctot := mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun σ _ => hCσ_nn σ)
  refine ⟨Ctot, hCtot, fun t ht x => ?_⟩
  have hle_im : ‖iteratedFDeriv ℝ n (pullbackScalar g (pauliJordanField m hm h)) (slicePoint t x)‖ ≤
      ‖(2 : ℝ) • Complex.imCLM‖ * ‖iteratedFDeriv ℝ n F (slicePoint t x)‖ := by
    rw [hφ_eq]
    exact ((2 : ℝ) • Complex.imCLM).norm_iteratedFDeriv_comp_left hF_smooth.contDiffAt (by simp)
  have hx_le : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [WithLp.ofLp_toLp] using PiLp.norm_apply_le (WithLp.toLp 2 x) i
  have h1x_pow : (1 + ‖x‖) ^ k ≤ (1 + ‖WithLp.toLp 2 x‖) ^ k :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg x)) (add_le_add le_rfl hx_le) k
  calc (1 + ‖x‖) ^ k *
        ‖iteratedFDeriv ℝ n (pullbackScalar g (pauliJordanField m hm h)) (slicePoint t x)‖
      ≤ (1 + ‖x‖) ^ k * (‖(2 : ℝ) • Complex.imCLM‖ * ‖iteratedFDeriv ℝ n F (slicePoint t x)‖) :=
        mul_le_mul_of_nonneg_left hle_im (pow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) k)
    _ ≤ ‖(2 : ℝ) • Complex.imCLM‖ *
          ((1 + ‖WithLp.toLp 2 x‖) ^ k *
            ∑ σ : Fin n → Fin 4,
              ‖iteratedFDeriv ℝ n F (slicePoint t x) (fun j => Pi.single (σ j) (1 : ℝ))‖) := by
        have h1 := multilinear_opNorm_le_sum_basis (iteratedFDeriv ℝ n F (slicePoint t x))
        have h2 := mul_le_mul h1x_pow h1 (norm_nonneg _)
          (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k)
        have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((2 : ℝ) • Complex.imCLM))
        linarith
    _ = ‖(2 : ℝ) • Complex.imCLM‖ *
          ∑ σ : Fin n → Fin 4,
            (1 + ‖WithLp.toLp 2 x‖) ^ k *
              ‖iteratedFDeriv ℝ n F (slicePoint t x) (fun j => Pi.single (σ j) (1 : ℝ))‖ := by
        rw [Finset.mul_sum]
    _ ≤ ‖(2 : ℝ) • Complex.imCLM‖ * ∑ σ : Fin n → Fin 4, Cσ σ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (norm_nonneg _)
        rw [hB_eval σ t x]
        exact hCσ σ t ht (WithLp.toLp 2 x)

private theorem poincarePoint_one (x : MinkowskiSpace) :
    poincarePoint (1 : PoincareGroup) x = x := by
  change (1 : RestrictedLorentzGroup).val.mulVec x + 0 = x
  rw [RestrictedLorentzGroup.one_val, Matrix.one_mulVec, add_zero]

private theorem pullbackScalar_one (φ : MinkowskiSpace → ℝ) :
    pullbackScalar (1 : PoincareGroup) φ = φ := by
  funext x
  exact congrArg φ (poincarePoint_one x)

private theorem pauliJordanField_t0_values (h : PauliJordan.SpatialSchwartz) :
    let T := canonicalScalarStressEnergy (2 * Real.pi) (pauliJordanField 1 one_pos h)
    (∀ x : Fin 3 → ℝ,
      quad (T (slicePoint 0 x)) stdTimeVec stdNullVec =
        2 * Real.pi ^ 2 * (h (WithLp.toLp 2 x)) ^ 2) ∧
    (∀ y : Fin 2 → ℝ,
      quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec =
        4 * Real.pi ^ 2 * (h (WithLp.toLp 2 (Fin.cons 0 y))) ^ 2) := by
  let φ := pauliJordanField 1 one_pos h
  let T := canonicalScalarStressEnergy (2 * Real.pi) φ
  have hkg : IsKleinGordonSolution (2 * Real.pi) φ := by
    simpa only [mul_one] using pauliJordanField_isKleinGordon 1 one_pos h
  have hφ0 (x : Fin 3 → ℝ) : φ (slicePoint 0 x) = 0 :=
    PauliJordan.classicalSolution_zero 1 one_pos h (WithLp.toLp 2 x)
  have hpd0 (x : Fin 3 → ℝ) : pd 0 φ (slicePoint 0 x) = 2 * Real.pi * h (WithLp.toLp 2 x) := by
    have hline : HasDerivAt (fun τ : ℝ => slicePoint 0 x + τ • Pi.single (0 : Fin 4) (1 : ℝ))
        (Pi.single (0 : Fin 4) (1 : ℝ)) 0 :=
      hasDerivAt_pi.mpr fun i => by
        simpa only [one_mul, zero_add, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hasDerivAt_const (0 : ℝ) (slicePoint 0 x i)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single (0 : Fin 4) (1 : ℝ) : MinkowskiSpace) i))
    have hfd : HasFDerivAt φ (fderiv ℝ φ (slicePoint 0 x))
        (slicePoint 0 x + (0 : ℝ) • Pi.single (0 : Fin 4) (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using
        (hkg.1.differentiable (by simp) (slicePoint 0 x)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun τ : ℝ => φ (slicePoint 0 x + τ • Pi.single (0 : Fin 4) (1 : ℝ))) =
        fun τ => PauliJordan.classicalSolution 1 one_pos h τ (WithLp.toLp 2 x) := by
      funext τ
      have hpt : slicePoint 0 x + τ • Pi.single (0 : Fin 4) (1 : ℝ) = slicePoint τ x := by
        ext a
        fin_cases a
        · change 0 + τ * 1 = τ; ring
        · change x 0 + τ * 0 = x 0; ring
        · change x 1 + τ * 0 = x 1; ring
        · change x 2 + τ * 0 = x 2; ring
      rw [hpt]
      rfl
    have h1 : HasDerivAt (fun τ => PauliJordan.classicalSolution 1 one_pos h τ (WithLp.toLp 2 x))
        (pd 0 φ (slicePoint 0 x)) 0 := by
      rw [← hfun]
      exact hcomp
    exact h1.unique (PauliJordan.hasDerivAt_classicalSolution_zero 1 one_pos h (WithLp.toLp 2 x))
  have hpdi (i : Fin 3) (x : Fin 3 → ℝ) : pd i.succ φ (slicePoint 0 x) = 0 := by
    have hline : HasDerivAt (fun τ : ℝ => slicePoint 0 x + τ • Pi.single i.succ (1 : ℝ))
        (Pi.single i.succ (1 : ℝ)) 0 :=
      hasDerivAt_pi.mpr fun a => by
        simpa only [one_mul, zero_add, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hasDerivAt_const (0 : ℝ) (slicePoint 0 x a)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i.succ (1 : ℝ) : MinkowskiSpace) a))
    have hfd : HasFDerivAt φ (fderiv ℝ φ (slicePoint 0 x))
        (slicePoint 0 x + (0 : ℝ) • Pi.single i.succ (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using
        (hkg.1.differentiable (by simp) (slicePoint 0 x)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun τ : ℝ => φ (slicePoint 0 x + τ • Pi.single i.succ (1 : ℝ))) = fun _ => 0 := by
      funext τ
      have hpt : slicePoint 0 x + τ • Pi.single i.succ (1 : ℝ) =
          slicePoint 0 (x + τ • Pi.single i (1 : ℝ)) := by
        ext a
        refine Fin.cases ?_ (fun k => ?_) a
        · change 0 + τ * (Pi.single i.succ (1 : ℝ) : MinkowskiSpace) 0 = 0
          simp
        · change x k + τ * (Pi.single i.succ (1 : ℝ) : MinkowskiSpace) k.succ =
              x k + τ * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k
          simp [Pi.single_apply, Fin.succ_inj]
      rw [hpt, hφ0]
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (pd i.succ φ (slicePoint 0 x)) 0 := by
      rw [← hfun]
      exact hcomp
    exact h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hpd1 (x : Fin 3 → ℝ) : pd (1 : Fin 4) φ (slicePoint 0 x) = 0 := hpdi 0 x
  have hpd2 (x : Fin 3 → ℝ) : pd (2 : Fin 4) φ (slicePoint 0 x) = 0 := hpdi 1 x
  have hpd3 (x : Fin 3 → ℝ) : pd (3 : Fin 4) φ (slicePoint 0 x) = 0 := hpdi 2 x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [quad_stdTimeVec_stdNullVec]
    have hinv : (minkowskiMat (d := 4))⁻¹ = minkowskiMat := minkowskiMat_inv_four
    have hkin : scalarKinetic (fun _ => minkowskiMat) φ (slicePoint 0 x) =
        -(2 * Real.pi ^ 2 * (h (WithLp.toLp 2 x)) ^ 2) := by
      unfold scalarKinetic
      rw [hinv]
      simp only [Fin.sum_univ_four, minkowskiMat, minkowskiDiag, Matrix.of_apply]
      norm_num
      rw [hpd0 x, hpd1 x, hpd2 x, hpd3 x]
      ring
    have hpot : canonicalScalarPotential (2 * Real.pi) (φ (slicePoint 0 x)) = 0 := by
      simp [canonicalScalarPotential, hφ0 x]
    change (pd 0 φ (slicePoint 0 x) * pd 0 φ (slicePoint 0 x) -
        minkowskiMat 0 0 * (scalarKinetic (fun _ => minkowskiMat) φ (slicePoint 0 x) +
          canonicalScalarPotential (2 * Real.pi) (φ (slicePoint 0 x)))) +
      (pd 0 φ (slicePoint 0 x) * pd 1 φ (slicePoint 0 x) -
        minkowskiMat 0 1 * (scalarKinetic (fun _ => minkowskiMat) φ (slicePoint 0 x) +
          canonicalScalarPotential (2 * Real.pi) (φ (slicePoint 0 x)))) = _
    have hη00 : minkowskiMat (d := 4) 0 0 = -1 := by simp [minkowskiMat, minkowskiDiag]
    have hη01 : minkowskiMat (d := 4) 0 1 = 0 := by simp [minkowskiMat, minkowskiDiag]
    rw [hη00, hη01, hkin, hpot, hpd0 x, hpd1 x]
    ring
  · have hnull : quad minkowskiMat stdNullVec stdNullVec = 0 := by
      rw [quad_minkowskiMat_expand]
      simp [stdNullVec]
    have hpt : stdEdgeParam 0 y = slicePoint 0 (Fin.cons 0 y) := by
      ext a
      fin_cases a <;> rfl
    rw [canonicalScalarStressEnergy_quad_null (2 * Real.pi) φ _ stdNullVec hnull, hpt,
      Fin.sum_univ_four]
    simp only [stdNullVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hpd0, hpd1, hpd2, hpd3]
    ring

theorem massive_kleinGordon_nullRay_positive_witness :
    ∃ (h : PauliJordan.SpatialSchwartz),
      let φ := pauliJordanField 1 one_pos h
      let T := canonicalScalarStressEnergy (2 * Real.pi) φ
      IsKleinGordonSolution (2 * Real.pi) φ ∧
      (∀ g : PoincareGroup, HasLocallyUniformSchwartzSlices (pullbackScalar g φ)) ∧
      SatisfiesDominantEnergyCondition T ∧
      (∀ s : ℝ, HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T s) s) ∧
      (∀ s : ℝ, HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T s) s) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (poincareWedgeEnergy (poincareCoverToGroup g) T)) s =
          2 * Real.pi * ∫ y : Fin 2 → ℝ,
            quad (T (poincareEdgeParam g s y)) (poincareNullDir g) (poincareNullDir g)) ∧
      nullRayWedgeEnergyFlux T 0 < 0 ∧
      0 < nullRayPlaneEnergyIntegral T 0 := by
  obtain ⟨h, -, hh_deriv⟩ := PauliJordan.classicalSolution_compact_nonzero 1 one_pos
  have hh0 : h 0 = 1 := by
    have hd := (PauliJordan.hasDerivAt_classicalSolution_zero 1 one_pos h 0).deriv
    rw [hd] at hh_deriv
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    exact mul_left_cancel₀ h2pi (hh_deriv.trans (mul_one _).symm)
  refine ⟨h, ?_⟩
  intro φ T
  have hkg : IsKleinGordonSolution (2 * Real.pi) φ := by
    simpa only [mul_one] using pauliJordanField_isKleinGordon 1 one_pos h
  have hsch : ∀ g : PoincareGroup, HasLocallyUniformSchwartzSlices (pullbackScalar g φ) :=
    fun g => pauliJordanField_poincare_schwartzSlices 1 one_pos h g
  have hsch1 : HasLocallyUniformSchwartzSlices φ := by
    simpa only [pullbackScalar_one] using hsch 1
  have hdec1 : HasLocallyUniformSliceDecay φ := hasLocallyUniformSliceDecay_of_schwartzSlices hsch1
  have hTdec : HasLocallyUniformTensorSliceDecay T := canonicalScalarStressEnergy_sliceDecay hdec1
  have hDOM : SatisfiesDominantEnergyCondition T :=
    canonicalScalarStressEnergy_dominantEnergyCondition (2 * Real.pi) φ
  obtain ⟨hflux_val, hplane_val⟩ := pauliJordanField_t0_values h
  have hflux_neg : nullRayWedgeEnergyFlux T 0 < 0 := by
    unfold nullRayWedgeEnergyFlux
    have hint_pos :
        0 < ∫ x in wedgeHalfSpace 0, quad (T (slicePoint 0 x)) stdTimeVec stdNullVec := by
      have hnonneg : 0 ≤ᵐ[volume.restrict (wedgeHalfSpace 0)]
          (fun x : Fin 3 → ℝ => quad (T (slicePoint 0 x)) stdTimeVec stdNullVec) :=
        ae_of_all _ fun x => show (0 : ℝ) ≤ quad (T (slicePoint 0 x)) stdTimeVec stdNullVec from by
          rw [hflux_val x]; positivity
      have hint_on :
          IntegrableOn (fun x : Fin 3 → ℝ => quad (T (slicePoint 0 x)) stdTimeVec stdNullVec)
            (wedgeHalfSpace 0) := by
        have hfun : (fun x : Fin 3 → ℝ => quad (T (slicePoint 0 x)) stdTimeVec stdNullVec) =
            fun x => T (slicePoint 0 (x + Pi.single 0 0)) 0 0 +
              T (slicePoint 0 (x + Pi.single 0 0)) 0 1 := by
          funext x
          rw [quad_stdTimeVec_stdNullVec]
          simp
        rw [hfun]
        exact (integrableOn_wedge_entry hTdec 0 0 0).add (integrableOn_wedge_entry hTdec 0 0 1)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_on]
      have hg_cont : Continuous (fun x : Fin 3 → ℝ => h (WithLp.toLp 2 x)) :=
        h.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
      let U : Set (Fin 3 → ℝ) := {x | 0 < h (WithLp.toLp 2 x)}
      have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
      have h0U : (0 : Fin 3 → ℝ) ∈ U := by
        change 0 < h (WithLp.toLp 2 (0 : Fin 3 → ℝ))
        change 0 < h 0
        rw [hh0]
        exact zero_lt_one
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
      let x₀ : Fin 3 → ℝ := Pi.single 0 (ε / 2)
      have hx₀_ball : x₀ ∈ Metric.ball (0 : Fin 3 → ℝ) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖x₀‖ ≤ ε / 2 := by
          rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
          intro i
          by_cases hi : i = 0
          · subst hi
            simp only [x₀, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hε), le_rfl]
          · simp only [x₀, Pi.single_eq_of_ne hi, norm_zero, (half_pos hε).le]
        linarith
      have hx₀_mem : x₀ ∈ U ∩ wedgeHalfSpace 0 := by
        refine ⟨hball hx₀_ball, ?_⟩
        change 0 < x₀ 0
        simp only [x₀, Pi.single_eq_same]
        exact half_pos hε
      have hopen_inter : IsOpen (U ∩ wedgeHalfSpace 0) :=
        hU_open.inter (isOpen_lt continuous_const (continuous_apply 0))
      have hsub : U ∩ wedgeHalfSpace 0 ⊆
          Function.support (fun x : Fin 3 → ℝ => quad (T (slicePoint 0 x)) stdTimeVec stdNullVec) ∩
            wedgeHalfSpace 0 := by
        intro x ⟨hxU, hxw⟩
        refine ⟨?_, hxw⟩
        rw [Function.mem_support, hflux_val x]
        have hpos : 0 < h (WithLp.toLp 2 x) := hxU
        exact (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hpos)).ne'
      exact lt_of_lt_of_le (hopen_inter.measure_pos volume ⟨x₀, hx₀_mem⟩) (measure_mono hsub)
    have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    nlinarith
  have hplane_pos : 0 < nullRayPlaneEnergyIntegral T 0 := by
    unfold nullRayPlaneEnergyIntegral
    have hint_pos : 0 < ∫ y : Fin 2 → ℝ, quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec := by
      have hnonneg : 0 ≤ᵐ[volume]
          (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) :=
        ae_of_all _ fun y =>
          show (0 : ℝ) ≤ quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec from by
            rw [hplane_val y]; positivity
      have hint_int : Integrable
          (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) := by
        obtain ⟨C, _, hC⟩ := hTdec.2 0 le_rfl
        have hcont : Continuous
            (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) := by
          have hfun : (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) =
              fun y => 4 * Real.pi ^ 2 * (h (WithLp.toLp 2 (Fin.cons 0 y))) ^ 2 :=
            funext hplane_val
          rw [hfun]
          have hcons_cont : Continuous (fun y : Fin 2 → ℝ => (Fin.cons 0 y : Fin 3 → ℝ)) := by
            refine continuous_pi fun i => ?_
            fin_cases i
            · exact continuous_const
            · exact continuous_apply 0
            · exact continuous_apply 1
          exact continuous_const.mul
            ((h.continuous.comp
              ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hcons_cont)).pow 2)
        refine (integrable_inv_one_add_norm_pow_five_fin2.const_mul (4 * C)).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
        have hpt : stdEdgeParam 0 y = slicePoint 0 (Fin.cons 0 y) := by
          ext a; fin_cases a <;> rfl
        have hnorm_le : ‖y‖ ≤ ‖(Fin.cons 0 y : Fin 3 → ℝ)‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro i
          exact norm_le_pi_norm (Fin.cons 0 y : Fin 3 → ℝ) i.succ
        have hy1 : (0 : ℝ) < 1 + ‖y‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)
        have hy5 : (0 : ℝ) < (1 + ‖y‖) ^ 5 := pow_pos hy1 5
        have hpow_le : (1 + ‖y‖) ^ 5 ≤ (1 + ‖(Fin.cons 0 y : Fin 3 → ℝ)‖) ^ 5 :=
          pow_le_pow_left₀ hy1.le (add_le_add le_rfl hnorm_le) 5
        have hent (a b : Fin 4) : |T (stdEdgeParam 0 y) a b| ≤ C * ((1 + ‖y‖) ^ 5)⁻¹ := by
          rw [hpt, mul_comm C, ← div_eq_inv_mul, le_div_iff₀ hy5]
          have hb := (hC 0 (by simp) (Fin.cons 0 y) a b 0).1
          exact (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)).trans
            (by rw [mul_comm]; exact hb)
        rw [Real.norm_eq_abs, quad_stdNullVec_stdNullVec]
        calc |T (stdEdgeParam 0 y) 0 0 + T (stdEdgeParam 0 y) 0 1 +
              T (stdEdgeParam 0 y) 1 0 + T (stdEdgeParam 0 y) 1 1|
            ≤ |T (stdEdgeParam 0 y) 0 0 + T (stdEdgeParam 0 y) 0 1 + T (stdEdgeParam 0 y) 1 0| +
              |T (stdEdgeParam 0 y) 1 1| := abs_add_le _ _
          _ ≤ (|T (stdEdgeParam 0 y) 0 0 + T (stdEdgeParam 0 y) 0 1| +
              |T (stdEdgeParam 0 y) 1 0|) + |T (stdEdgeParam 0 y) 1 1| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|T (stdEdgeParam 0 y) 0 0| + |T (stdEdgeParam 0 y) 0 1|) +
              |T (stdEdgeParam 0 y) 1 0|) + |T (stdEdgeParam 0 y) 1 1| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ ((C * ((1 + ‖y‖) ^ 5)⁻¹ + C * ((1 + ‖y‖) ^ 5)⁻¹) +
              C * ((1 + ‖y‖) ^ 5)⁻¹) + C * ((1 + ‖y‖) ^ 5)⁻¹ :=
              add_le_add (add_le_add (add_le_add (hent 0 0) (hent 0 1)) (hent 1 0)) (hent 1 1)
          _ = 4 * C * ((1 + ‖y‖) ^ 5)⁻¹ := by ring
      rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint_int]
      have hcons_cont : Continuous (fun y : Fin 2 → ℝ => (Fin.cons 0 y : Fin 3 → ℝ)) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const
        · exact continuous_apply 0
        · exact continuous_apply 1
      let V : Set (Fin 2 → ℝ) := {y | 0 < h (WithLp.toLp 2 (Fin.cons 0 y))}
      have hV_open : IsOpen V :=
        isOpen_lt continuous_const
          (h.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hcons_cont))
      have h0V : (0 : Fin 2 → ℝ) ∈ V := by
        change 0 < h (WithLp.toLp 2 (Fin.cons 0 (0 : Fin 2 → ℝ)))
        have hz : WithLp.toLp 2 (Fin.cons 0 (0 : Fin 2 → ℝ) : Fin 3 → ℝ) = 0 := by
          ext i; fin_cases i <;> rfl
        rw [hz, hh0]
        exact zero_lt_one
      have hsub : V ⊆
          Function.support
            (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) := by
        intro y hy
        rw [Function.mem_support, hplane_val y]
        have hpos : 0 < h (WithLp.toLp 2 (Fin.cons 0 y)) := hy
        exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (sq_pos_of_pos hpos)).ne'
      exact lt_of_lt_of_le (hV_open.measure_pos volume ⟨0, h0V⟩) (measure_mono hsub)
    exact mul_pos (mul_pos two_pos Real.pi_pos) hint_pos
  exact ⟨hkg, hsch, hDOM,
    fun s => (kleinGordon_nullRayWedgeEnergy_derivatives hkg hdec1 s).1,
    fun s => (kleinGordon_nullRayWedgeEnergy_derivatives hkg hdec1 s).2.2.2.1,
    fun g s => (kleinGordon_schwartzSlices_poincareCover_nullRay_secondDeriv g hkg
      (hsch (poincareCoverToGroup g)) s).2.2.2.1,
    hflux_neg, hplane_pos⟩

theorem dominantEnergyCondition_necessary_for_monotonicity_control :
    ∃ (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ x, (T x)ᵀ = T x) ∧
      FlatConserved T ∧
      HasLocallyUniformTensorSliceDecay T ∧
      ¬ SatisfiesDominantEnergyCondition T ∧
      0 < nullRayWedgeEnergyFlux T 0 ∧
      HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T 0) 0 ∧
      HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T 0) 0 ∧
      nullRayPlaneEnergyIntegral T 0 < 0 := by
  obtain ⟨h, hkg, hsch, -, -, -, -, hflux0, hplane0⟩ := massive_kleinGordon_nullRay_positive_witness
  let φ := pauliJordanField 1 one_pos h
  let T₀ := canonicalScalarStressEnergy (2 * Real.pi) φ
  let T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => -(T₀ x)
  have hsch1 : HasLocallyUniformSchwartzSlices φ := by
    simpa only [pullbackScalar_one] using hsch 1
  have hT₀dec : HasLocallyUniformTensorSliceDecay T₀ :=
    canonicalScalarStressEnergy_sliceDecay (hasLocallyUniformSliceDecay_of_schwartzSlices hsch1)
  have hT₀cons : FlatConserved T₀ := canonicalScalarStressEnergy_conserved hkg
  have hpd_neg (a b c : Fin 4) (x : MinkowskiSpace) :
      pd c (fun y => T y a b) x = -pd c (fun y => T₀ y a b) x := by
    have hfun : (fun y => T y a b) = -(fun y => T₀ y a b) := funext fun _ => rfl
    rw [pd, hfun, fderiv_neg]
    rfl
  have hsym : ∀ x, (T x)ᵀ = T x := fun x => by
    change (-(T₀ x))ᵀ = -(T₀ x)
    rw [Matrix.transpose_neg, canonicalScalarStressEnergy_symm]
  have hcons : FlatConserved T := by
    intro x ν
    have hsum : (∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => T y μ ν) x) =
        -(∑ μ : Fin 4, minkowskiMat μ μ * pd μ (fun y => T₀ y μ ν) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hpd_neg μ ν μ x, mul_neg]
    rw [hsum, hT₀cons x ν, neg_zero]
  have hdec : HasLocallyUniformTensorSliceDecay T := by
    refine ⟨fun a b => (hT₀dec.1 a b).neg, fun R hR => ?_⟩
    obtain ⟨C, hC, hb⟩ := hT₀dec.2 R hR
    refine ⟨C, hC, fun t ht x a b c => ?_⟩
    have hpt := hb t ht x a b c
    refine ⟨?_, ?_⟩
    · change (1 + ‖x‖) ^ 5 * |-(T₀ (slicePoint t x) a b)| ≤ C
      rw [abs_neg]
      exact hpt.1
    · rw [hpd_neg a b c, abs_neg]
      exact hpt.2
  have hquad_neg (x u v : MinkowskiSpace) : quad (T x) u v = -quad (T₀ x) u v := by
    simp only [T, quad, Matrix.neg_mulVec, dotProduct_neg]
  have hflux_eq : nullRayWedgeEnergyFlux T 0 = -nullRayWedgeEnergyFlux T₀ 0 := by
    unfold nullRayWedgeEnergyFlux
    have hfun : (fun x : Fin 3 → ℝ => quad (T (slicePoint 0 x)) stdTimeVec stdNullVec) =
        fun x => -quad (T₀ (slicePoint 0 x)) stdTimeVec stdNullVec :=
      funext fun x => hquad_neg (slicePoint 0 x) stdTimeVec stdNullVec
    rw [hfun, integral_neg]
    ring
  have hplane_eq : nullRayPlaneEnergyIntegral T 0 = -nullRayPlaneEnergyIntegral T₀ 0 := by
    unfold nullRayPlaneEnergyIntegral
    have hfun : (fun y : Fin 2 → ℝ => quad (T (stdEdgeParam 0 y)) stdNullVec stdNullVec) =
        fun y => -quad (T₀ (stdEdgeParam 0 y)) stdNullVec stdNullVec :=
      funext fun y => hquad_neg (stdEdgeParam 0 y) stdNullVec stdNullVec
    rw [hfun, integral_neg]
    ring
  have hflux_pos : 0 < nullRayWedgeEnergyFlux T 0 := by linarith
  have hplane_neg : nullRayPlaneEnergyIntegral T 0 < 0 := by linarith
  have hnotDOM : ¬ SatisfiesDominantEnergyCondition T := fun hDOM => by
    have hle := nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition hDOM 0
    linarith
  exact ⟨T, hsym, hcons, hdec, hnotDOM, hflux_pos,
    nullRayWedgeEnergy_hasDerivAt hsym hcons hdec 0,
    (nullRayWedgeEnergy_hasSecondDerivAt hsym hcons hdec 0).2.1,
    hplane_neg⟩

end ConcreteWitnessesAndControls

assert_pure_kernel stdNullVec
assert_pure_kernel stdTimeVec
assert_pure_kernel slicePoint
assert_pure_kernel stdEdgeParam
assert_pure_kernel poincareEdgeParam
assert_pure_kernel poincareNullDir
assert_pure_kernel canonicalScalarStressEnergy
assert_pure_kernel nullRayWedgeEnergy
assert_pure_kernel nullRayWedgeEnergyFlux
assert_pure_kernel nullRayPlaneEnergyIntegral
assert_pure_kernel poincareWedgeEnergy
assert_pure_kernel poincareWedgeEnergyFlux
assert_pure_kernel poincarePlaneEnergyIntegral
assert_pure_kernel pauliJordanField

assert_pure_kernel hasLocallyUniformSliceDecay_of_schwartzSlices
assert_pure_kernel canonicalScalarStressEnergy_sliceDecay
assert_pure_kernel canonicalScalarStressEnergy_symm
assert_pure_kernel canonicalScalarStressEnergy_quad_null
assert_pure_kernel flatConserved_iff_divergence_zero
assert_pure_kernel canonicalScalarStressEnergy_conserved
assert_pure_kernel canonicalScalarStressEnergy_dominantEnergyCondition
assert_pure_kernel isFutureCausal_lorentzAction
assert_pure_kernel pullbackTensor_symm
assert_pure_kernel pullbackTensor_conserved
assert_pure_kernel pullbackTensor_dominantEnergyCondition
assert_pure_kernel pullbackScalar_kleinGordon
assert_pure_kernel canonicalScalarStressEnergy_pullback
assert_pure_kernel poincareWedgeEnergy_eq_pullback
assert_pure_kernel poincareWedgeEnergyFlux_eq_pullback
assert_pure_kernel poincarePlaneEnergyIntegral_eq_pullback
assert_pure_kernel poincareWedgeEnergy_canonicalScalar_eq_pullback
assert_pure_kernel nullRayWedgeEnergy_hasDerivAt
assert_pure_kernel nullRayWedgeEnergy_hasSecondDerivAt
assert_pure_kernel nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition
assert_pure_kernel nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
assert_pure_kernel kleinGordon_nullRayWedgeEnergy_derivatives
assert_pure_kernel kleinGordon_nullRayWedgeEnergy_antitone
assert_pure_kernel kleinGordon_schwartzSlices_nullRayWedgeEnergy_derivatives
assert_pure_kernel poincareWedgeEnergy_derivatives
assert_pure_kernel poincareWedgeEnergy_antitone_of_dominantEnergyCondition
assert_pure_kernel kleinGordon_poincareWedgeEnergy_derivatives
assert_pure_kernel kleinGordon_poincareCover_nullRay_secondDeriv
assert_pure_kernel kleinGordon_schwartzSlices_poincareCover_nullRay_secondDeriv
assert_pure_kernel kleinGordon_poincareCover_nullRay_antitone
assert_pure_kernel pauliJordanField_isKleinGordon
assert_pure_kernel pauliJordanField_poincare_schwartzSlices
assert_pure_kernel massive_kleinGordon_nullRay_positive_witness
assert_pure_kernel dominantEnergyCondition_necessary_for_monotonicity_control

assert_no_sorry hasLocallyUniformSliceDecay_of_schwartzSlices
assert_no_sorry canonicalScalarStressEnergy_sliceDecay
assert_no_sorry canonicalScalarStressEnergy_symm
assert_no_sorry canonicalScalarStressEnergy_quad_null
assert_no_sorry flatConserved_iff_divergence_zero
assert_no_sorry canonicalScalarStressEnergy_conserved
assert_no_sorry canonicalScalarStressEnergy_dominantEnergyCondition
assert_no_sorry isFutureCausal_lorentzAction
assert_no_sorry pullbackTensor_symm
assert_no_sorry pullbackTensor_conserved
assert_no_sorry pullbackTensor_dominantEnergyCondition
assert_no_sorry pullbackScalar_kleinGordon
assert_no_sorry canonicalScalarStressEnergy_pullback
assert_no_sorry poincareWedgeEnergy_eq_pullback
assert_no_sorry poincareWedgeEnergyFlux_eq_pullback
assert_no_sorry poincarePlaneEnergyIntegral_eq_pullback
assert_no_sorry poincareWedgeEnergy_canonicalScalar_eq_pullback
assert_no_sorry nullRayWedgeEnergy_hasDerivAt
assert_no_sorry nullRayWedgeEnergy_hasSecondDerivAt
assert_no_sorry nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition
assert_no_sorry nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
assert_no_sorry kleinGordon_nullRayWedgeEnergy_derivatives
assert_no_sorry kleinGordon_nullRayWedgeEnergy_antitone
assert_no_sorry kleinGordon_schwartzSlices_nullRayWedgeEnergy_derivatives
assert_no_sorry poincareWedgeEnergy_derivatives
assert_no_sorry poincareWedgeEnergy_antitone_of_dominantEnergyCondition
assert_no_sorry kleinGordon_poincareWedgeEnergy_derivatives
assert_no_sorry kleinGordon_poincareCover_nullRay_secondDeriv
assert_no_sorry kleinGordon_schwartzSlices_poincareCover_nullRay_secondDeriv
assert_no_sorry kleinGordon_poincareCover_nullRay_antitone
assert_no_sorry pauliJordanField_isKleinGordon
assert_no_sorry pauliJordanField_poincare_schwartzSlices
assert_no_sorry massive_kleinGordon_nullRay_positive_witness
assert_no_sorry dominantEnergyCondition_necessary_for_monotonicity_control

assert_statement_coupled flatConserved_iff_divergence_zero [FlatConserved, divergence, minkowskiMat]
assert_statement_coupled canonicalScalarStressEnergy_conserved
  [IsKleinGordonSolution, FlatConserved, canonicalScalarStressEnergy]
assert_statement_coupled canonicalScalarStressEnergy_dominantEnergyCondition
  [SatisfiesDominantEnergyCondition, canonicalScalarStressEnergy]
assert_statement_coupled pullbackTensor_conserved [FlatConserved, pullbackTensor]
assert_statement_coupled pullbackTensor_dominantEnergyCondition
  [SatisfiesDominantEnergyCondition, pullbackTensor]
assert_statement_coupled pullbackScalar_kleinGordon [IsKleinGordonSolution, pullbackScalar]
assert_statement_coupled canonicalScalarStressEnergy_pullback
  [canonicalScalarStressEnergy, pullbackScalar, pullbackTensor]
assert_statement_coupled nullRayWedgeEnergy_hasDerivAt
  [FlatConserved, nullRayWedgeEnergy, nullRayWedgeEnergyFlux]
assert_statement_coupled nullRayWedgeEnergy_hasSecondDerivAt
  [FlatConserved, nullRayWedgeEnergy, nullRayWedgeEnergyFlux, nullRayPlaneEnergyIntegral]
assert_statement_coupled nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition
  [SatisfiesDominantEnergyCondition, nullRayWedgeEnergyFlux]
assert_statement_coupled nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
  [FlatConserved, SatisfiesDominantEnergyCondition, nullRayWedgeEnergy]
assert_statement_coupled kleinGordon_nullRayWedgeEnergy_derivatives
  [IsKleinGordonSolution, canonicalScalarStressEnergy, nullRayWedgeEnergy,
    nullRayPlaneEnergyIntegral]
assert_statement_coupled kleinGordon_nullRayWedgeEnergy_antitone
  [IsKleinGordonSolution, canonicalScalarStressEnergy, nullRayWedgeEnergy]
assert_statement_coupled kleinGordon_schwartzSlices_nullRayWedgeEnergy_derivatives
  [IsKleinGordonSolution, HasLocallyUniformSchwartzSlices, canonicalScalarStressEnergy,
    nullRayWedgeEnergy]
assert_statement_coupled poincareWedgeEnergy_derivatives
  [FlatConserved, poincareWedgeEnergy, poincareWedgeEnergyFlux, poincarePlaneEnergyIntegral]
assert_statement_coupled poincareWedgeEnergy_antitone_of_dominantEnergyCondition
  [FlatConserved, SatisfiesDominantEnergyCondition, poincareWedgeEnergy]
assert_statement_coupled kleinGordon_poincareWedgeEnergy_derivatives
  [IsKleinGordonSolution, canonicalScalarStressEnergy, poincareWedgeEnergy,
    poincarePlaneEnergyIntegral]
assert_statement_coupled kleinGordon_poincareCover_nullRay_secondDeriv
  [IsKleinGordonSolution, canonicalScalarStressEnergy, poincareWedgeEnergy, poincareEdgeParam,
    poincareNullDir, quad]
assert_statement_coupled kleinGordon_schwartzSlices_poincareCover_nullRay_secondDeriv
  [IsKleinGordonSolution, HasLocallyUniformSchwartzSlices, canonicalScalarStressEnergy,
    poincareEdgeParam, poincareNullDir, quad]
assert_statement_coupled kleinGordon_poincareCover_nullRay_antitone
  [IsKleinGordonSolution, canonicalScalarStressEnergy, poincareWedgeEnergy]
assert_statement_coupled pauliJordanField_isKleinGordon [IsKleinGordonSolution, pauliJordanField]
assert_statement_coupled pauliJordanField_poincare_schwartzSlices
  [HasLocallyUniformSchwartzSlices, pullbackScalar, pauliJordanField]
assert_statement_coupled massive_kleinGordon_nullRay_positive_witness
  [pauliJordanField, canonicalScalarStressEnergy, poincareEdgeParam, poincareNullDir, quad]
assert_statement_coupled dominantEnergyCondition_necessary_for_monotonicity_control
  [FlatConserved, SatisfiesDominantEnergyCondition, nullRayWedgeEnergy, nullRayPlaneEnergyIntegral]

end PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative

end
