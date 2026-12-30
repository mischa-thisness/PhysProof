import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.PauliJordanLocalEnergy
import PhysProof.Physics.QFT.FreeField.PauliJordanCausalSupport
import PhysProof.Physics.Gravity.CurvedFieldConservation

/-! Classical Wave and Coherent Modular Energy — Free massive wave φ_f (M = 2πm) and scalarStressEnergy; wedgeCoherentModularEnergy = 2π ∫ x₁ T₀₀(0,x) for all Schwartz f (flat metric, free scalar, coherent Weyl states only). -/

noncomputable section

open MeasureTheory FourierTransform Matrix
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open scoped Topology ContDiff Laplacian BigOperators ComplexConjugate

namespace PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy

def spacetimePoint (t : ℝ) (x : PauliJordan.Momentum) : MinkowskiSpace :=
  Fin.cons t (WithLp.ofLp x)

theorem spacetimePoint_zero (t : ℝ) (x : PauliJordan.Momentum) :
    spacetimePoint t x 0 = t := rfl

theorem spacetimePoint_succ (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    spacetimePoint t x i.succ = x i := rfl

def canonicalWaveScale : ℝ :=
  1 / Real.sqrt (2 * Real.pi)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℂ :=
  ∫ p : PauliJordan.Momentum,
    Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f x).im)

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  CurvedFieldConservation.scalarStressEnergy
    (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
    (classicalWave m hm f) (classicalMassPotential m) x

def generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) : ℝ :=
  (1 / (2 * Real.pi)) *
    (deriv (fun τ : ℝ => PauliJordan.classicalSolution m hm φ₀ τ x) t +
      PauliJordan.classicalSolution m hm π₀ t x)

def pauliJordanWave (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz)
    (x : MinkowskiSpace) : ℝ :=
  PauliJordan.classicalSolution m hm h (x 0) (WithLp.toLp 2 (fun i : Fin 3 => x i.succ))

def massShellInverseEnergyMultiplier (m : ℝ) (hm : 0 < m) :
    SchwartzMap PauliJordan.Momentum ℂ →L[ℂ] SchwartzMap PauliJordan.Momentum ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun p : PauliJordan.Momentum =>
    ((1 / (2 * onShellEnergy m hm p) : ℝ) : ℂ))

def classicalWaveSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := PauliJordan.Momentum)).toContinuousLinearEquiv F
  let phi0Hat : SchwartzMap PauliJordan.Momentum ℂ :=
    (-Complex.I * (canonicalWaveScale : ℂ)) •
      massShellInverseEnergyMultiplier m hm (Fconj - Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) phi0Hat)

def classicalWaveTimeDerivSliceZero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    PauliJordan.SpatialSchwartz :=
  let F : SchwartzMap PauliJordan.Momentum ℂ := massShellRestrictionSchwartz m hm f
  let Fconj : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap F
  let Fneg : SchwartzMap PauliJordan.Momentum ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := PauliJordan.Momentum)).toContinuousLinearEquiv F
  let pi0Hat : SchwartzMap PauliJordan.Momentum ℂ :=
    ((canonicalWaveScale * Real.pi : ℝ) : ℂ) • (Fconj + Fneg)
  SchwartzMap.postcompCLM Complex.reCLM
    (fourierInvCLM ℂ (SchwartzMap PauliJordan.Momentum ℂ) pi0Hat)

def classicalWaveSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ) :
    PauliJordan.SpatialSchwartz :=
  classicalWaveSliceZero m hm
    (poincareActTestFn ((Pi.single (0 : Fin 4) (-t) : MinkowskiSpace), (1 : SL2C)) f)

def classicalWaveTimeDerivSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ) :
    PauliJordan.SpatialSchwartz :=
  classicalWaveTimeDerivSliceZero m hm
    (poincareActTestFn ((Pi.single (0 : Fin 4) (-t) : MinkowskiSpace), (1 : SL2C)) f)

def classicalWaveDerivSlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ)
    (a : Fin 4) : PauliJordan.SpatialSchwartz :=
  Fin.cases (classicalWaveTimeDerivSlice m hm f t)
    (fun i => PauliJordan.spatialCoordinateDeriv i (classicalWaveSlice m hm f t)) a

def classicalWaveStressEnergySlice (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (t : ℝ)
    (a b : Fin 4) : PauliJordan.SpatialSchwartz :=
  let d := classicalWaveDerivSlice m hm f t
  let φ := classicalWaveSlice m hm f t
  let kin : PauliJordan.SpatialSchwartz :=
    (1 / 2 : ℝ) • ∑ c : Fin 4,
      CurvedNullToTensor.minkowskiMat (d := 4) c c •
        SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (d c) (d c)
  let pot : PauliJordan.SpatialSchwartz :=
    ((2 * Real.pi * m) ^ 2 / 2 : ℝ) •
      SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) φ φ
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (d a) (d b) -
    CurvedNullToTensor.minkowskiMat (d := 4) a b • (kin + pot)

section ClassicalWaveCore

theorem classicalWave_add (m : ℝ) (hm : 0 < m) (f g : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWave m hm (f + g) x = classicalWave m hm f x + classicalWave m hm g x := by
  sorry

theorem classicalWave_smul (m : ℝ) (hm : 0 < m) (r : ℝ) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWave m hm (r • f) x = r * classicalWave m hm f x := by
  sorry

theorem classicalWave_eq_neg_pauliJordan_translate (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm f x =
      -canonicalWaveScale *
        PauliJordan.distribution m hm (poincareActTestFn (-x, (1 : SL2C)) f) := by
  sorry

theorem classicalWave_eq_integral_classicalSolution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWave m hm f (spacetimePoint t x) =
      canonicalWaveScale *
        ∫ s : ℝ, PauliJordan.classicalSolution m hm (PauliJordan.spatialSlice f s) (t - s) x := by
  sorry

theorem contDiff_classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    ContDiff ℝ ∞ (classicalWave m hm f) := by
  sorry

theorem pd_classicalWave (m : ℝ) (hm : 0 < m) (a : Fin 4) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CoordinateCurvature.pd a (classicalWave m hm f) x =
      classicalWave m hm (PauliJordan.coordinateDeriv a f) x := by
  sorry

theorem classicalWave_kleinGordon (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CoordinateCurvature.pd 0 (CoordinateCurvature.pd 0 (classicalWave m hm f)) x -
      (∑ i : Fin 3,
        CoordinateCurvature.pd i.succ (CoordinateCurvature.pd i.succ (classicalWave m hm f)) x) +
      (2 * Real.pi * m) ^ 2 * classicalWave m hm f x = 0 := by
  sorry

theorem classicalWave_covariantDalembertian (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    CurvedFieldConservation.covariantDalembertian
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) (classicalWave m hm f) x =
      deriv (classicalMassPotential m) (classicalWave m hm f x) := by
  sorry

end ClassicalWaveCore

section WeylNormalization

theorem classicalWave_smearing_eq_pauliJordan_correlation (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    ∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x =
      canonicalWaveScale * PauliJordan.distribution m hm (PauliJordan.correlation f g) := by
  sorry

theorem classicalWave_weyl_characteristic (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) (t : ℝ) :
    inner ℂ (wedgeWeylState m hm f)
        (((BoseFockSpace.segalUnitaryGroup (massShellRestriction m hm g)).U
          (canonicalWaveScale * t)).toClm (wedgeWeylState m hm f)) =
      Complex.exp
        ((-(canonicalWaveScale ^ 2 * t ^ 2 / 2 * ‖massShellRestriction m hm g‖ ^ 2) : ℝ) +
          Complex.I * (t : ℂ) *
            ((∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x : ℝ) : ℂ)) := by
  sorry

theorem hasDerivAt_classicalWave_weyl_characteristic (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    HasDerivAt
      (fun t : ℝ =>
        inner ℂ (wedgeWeylState m hm f)
          (((BoseFockSpace.segalUnitaryGroup (massShellRestriction m hm g)).U
            (canonicalWaveScale * t)).toClm (wedgeWeylState m hm f)))
      (Complex.I *
        ((∫ x : PauliJordan.Position, classicalWave m hm f (WithLp.ofLp x) * g x : ℝ) : ℂ))
      0 := by
  sorry

theorem canonical_segal_commutator_eq_unit_pauliJordan (m : ℝ) (hm : 0 < m)
    (f g : SchwartzSpace4) :
    canonicalWaveScale ^ 2 *
        (2 * (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im) =
      (1 / (2 * Real.pi)) * PauliJordan.distribution m hm (PauliJordan.correlation f g) := by
  sorry

end WeylNormalization

section PoincareAndCausalSupport

theorem classicalWave_poincareActTestFn (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g f) x =
      classicalWave m hm f (((sl2c_to_lorentz g.2)⁻¹).val.mulVec (x - g.1)) := by
  sorry

theorem classicalWave_poincareActTestFn_inv (m : ℝ) (hm : 0 < m) (g : PoincareCover)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn g⁻¹ f) x =
      classicalWave m hm f ((sl2c_to_lorentz g.2).val.mulVec x + g.1) := by
  sorry

theorem classicalWave_translate (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWave m hm (poincareActTestFn (v, (1 : SL2C)) f) x =
      classicalWave m hm f (x - v) := by
  sorry

theorem classicalWave_eq_zero_of_spacelike (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace)
    (hspace : ∀ y : PauliJordan.Position, f y ≠ 0 →
      lorentzInner (x - WithLp.ofLp y) (x - WithLp.ofLp y) > 0) :
    classicalWave m hm f x = 0 := by
  sorry

end PoincareAndCausalSupport

section SchwartzSlicesAndCauchyData

theorem classicalWaveSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveSlice m hm f t x = classicalWave m hm f (spacetimePoint t x) := by
  sorry

theorem classicalWaveTimeDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWaveTimeDerivSlice m hm f t x =
      CoordinateCurvature.pd 0 (classicalWave m hm f) (spacetimePoint t x) := by
  sorry

theorem classicalWaveDerivSlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (a : Fin 4) (x : PauliJordan.Momentum) :
    classicalWaveDerivSlice m hm f t a x =
      CoordinateCurvature.pd a (classicalWave m hm f) (spacetimePoint t x) := by
  sorry

theorem classicalWave_locallyUniform_spatialDecay (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ), |t| ≤ R → ∀ (x : PauliJordan.Momentum),
        (1 + ‖x‖) ^ k * |classicalWave m hm f (spacetimePoint t x)| ≤ C := by
  sorry

theorem contDiff_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) :
    ContDiff ℝ ∞
      (fun z : PauliJordan.ClassicalParameter => generalClassicalSolution m hm φ₀ π₀ z.1 z.2) := by
  sorry

theorem generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm φ₀ π₀ 0 x = φ₀ x := by
  sorry

theorem hasDerivAt_generalClassicalSolution_zero (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (x : PauliJordan.Momentum) :
    HasDerivAt (fun t : ℝ => generalClassicalSolution m hm φ₀ π₀ t x) (π₀ x) 0 := by
  sorry

theorem generalClassicalSolution_kleinGordon (m : ℝ) (hm : 0 < m)
    (φ₀ π₀ : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    deriv (deriv (fun s : ℝ => generalClassicalSolution m hm φ₀ π₀ s x)) t -
      Δ (fun y : PauliJordan.Momentum => generalClassicalSolution m hm φ₀ π₀ t y) x +
      (2 * Real.pi * m) ^ 2 * generalClassicalSolution m hm φ₀ π₀ t x = 0 := by
  sorry

theorem classicalWave_eq_generalClassicalSolution (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (t : ℝ) (x : PauliJordan.Momentum) :
    classicalWave m hm f (spacetimePoint t x) =
      generalClassicalSolution m hm
        (classicalWaveSlice m hm f 0) (classicalWaveTimeDerivSlice m hm f 0) t x := by
  sorry

theorem generalClassicalSolution_zero_initialField (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    generalClassicalSolution m hm 0 ((2 * Real.pi) • h) t x =
      PauliJordan.classicalSolution m hm h t x := by
  sorry

theorem pauliJordanWave_localEnergy_eq_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 0 =
      PauliJordan.localEnergy m hm h (t, x) := by
  sorry

theorem pauliJordanWave_localFlux_eq_neg_scalarStressEnergy (m : ℝ) (hm : 0 < m)
    (h : PauliJordan.SpatialSchwartz) (t : ℝ) (x : PauliJordan.Momentum) (i : Fin 3) :
    CurvedFieldConservation.scalarStressEnergy
        (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
        (pauliJordanWave m hm h) (classicalMassPotential m) (spacetimePoint t x) 0 i.succ =
      -PauliJordan.localFlux m hm h (t, x) i := by
  sorry

end SchwartzSlicesAndCauchyData

section StressEnergyTensor

theorem classicalWaveStressEnergy_symm (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    (classicalWaveStressEnergy m hm f x)ᵀ = classicalWaveStressEnergy m hm f x := by
  sorry

theorem classicalWaveStressEnergy_smooth (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    CoordinateCurvature.Smooth Set.univ (classicalWaveStressEnergy m hm f) := by
  sorry

theorem classicalWaveStressEnergy_conserved (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) (e : Fin 4) :
    CoordinateCurvature.divergence (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
      (classicalWaveStressEnergy m hm f) e x = 0 := by
  sorry

theorem classicalWaveStressEnergy_zero_zero (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) :
    classicalWaveStressEnergy m hm f x 0 0 =
      (CoordinateCurvature.pd 0 (classicalWave m hm f) x ^ 2 +
        (∑ i : Fin 3, CoordinateCurvature.pd i.succ (classicalWave m hm f) x ^ 2) +
        (2 * Real.pi * m) ^ 2 * classicalWave m hm f x ^ 2) / 2 := by
  sorry

theorem classicalWaveStressEnergy_zero_succ (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (x : MinkowskiSpace) (i : Fin 3) :
    classicalWaveStressEnergy m hm f x 0 i.succ =
      CoordinateCurvature.pd 0 (classicalWave m hm f) x *
        CoordinateCurvature.pd i.succ (classicalWave m hm f) x := by
  sorry

theorem classicalWaveStressEnergy_zero_zero_nonneg (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    0 ≤ classicalWaveStressEnergy m hm f x 0 0 := by
  sorry

theorem abs_classicalWaveStressEnergy_zero_succ_le (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) (i : Fin 3) :
    |classicalWaveStressEnergy m hm f x 0 i.succ| ≤
      classicalWaveStressEnergy m hm f x 0 0 := by
  sorry

theorem classicalWaveStressEnergy_null_contraction (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x k : MinkowskiSpace)
    (hk : k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0) :
    k ⬝ᵥ (classicalWaveStressEnergy m hm f x *ᵥ k) =
      (∑ a : Fin 4, k a * CoordinateCurvature.pd a (classicalWave m hm f) x) ^ 2 := by
  sorry

theorem classicalWaveStressEnergySlice_apply (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (t : ℝ) (a b : Fin 4) (x : PauliJordan.Momentum) :
    classicalWaveStressEnergySlice m hm f t a b x =
      classicalWaveStressEnergy m hm f (spacetimePoint t x) a b := by
  sorry

theorem classicalWaveStressEnergy_poincareActTestFn_inv (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) (x : MinkowskiSpace) :
    classicalWaveStressEnergy m hm (poincareActTestFn g⁻¹ f) x =
      (sl2c_to_lorentz g.2).val.transpose *
        classicalWaveStressEnergy m hm f ((sl2c_to_lorentz g.2).val.mulVec x + g.1) *
        (sl2c_to_lorentz g.2).val := by
  sorry

theorem classicalWaveStressEnergy_eq_zero_of_rightRindlerWedge_support
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge)
    (x : PauliJordan.Momentum) (hx : x 0 ≤ 0) :
    classicalWaveStressEnergy m hm f (spacetimePoint 0 x) = 0 := by
  sorry

end StressEnergyTensor

section ModularEnergyIdentity

theorem integrable_boost_classicalWaveStressEnergy (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    Integrable (fun x : PauliJordan.Momentum =>
      x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0) := by
  sorry

theorem classicalWave_totalEnergy_eq_massShell (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∫ x : PauliJordan.Momentum,
        classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      Real.pi * ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm f p‖ ^ 2 := by
  sorry

theorem classicalWave_totalEnergy_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 =
      wedgeShiftEnergyFlux m hm ![0, 1, 0, 0] f := by
  sorry

theorem classicalWave_totalMomentum_eq (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1 =
      wedgeShiftEnergyFlux m hm ![1, 0, 0, 0] f := by
  sorry

theorem wedgeShiftEnergyFlux_eq_stressEnergy_integral (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    wedgeShiftEnergyFlux m hm v f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          (v 1 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 +
            v 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 1) := by
  sorry

theorem classicalWave_ne_zero_iff_restriction_ne_zero (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    (∃ x : MinkowskiSpace, classicalWave m hm f x ≠ 0) ↔
      massShellRestriction m hm f ≠ 0 := by
  sorry

theorem wedgeCoherentModularEnergy_eq_boost_stressEnergy_integral
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum,
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  sorry

theorem wedgeCoherentModularEnergy_eq_halfspace_of_rightRindlerWedge_support
    (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (hfW : Function.support (f : PauliJordan.Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' rightRindlerWedge) :
    wedgeCoherentModularEnergy m hm f =
      2 * Real.pi *
        ∫ x : PauliJordan.Momentum in {x : PauliJordan.Momentum | 0 < x 0},
          x 0 * classicalWaveStressEnergy m hm f (spacetimePoint 0 x) 0 0 := by
  sorry

end ModularEnergyIdentity

section Witnesses

theorem classicalWave_rightWedge_nonzero_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge ∧
      0 < wedgeCoherentModularEnergy 1 one_pos f ∧
      wedgeCoherentModularEnergy 1 one_pos f =
        2 * Real.pi *
          ∫ x : PauliJordan.Momentum,
            x 0 * classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 ∧
      (∀ x : MinkowskiSpace, ∀ e : Fin 4,
        CoordinateCurvature.divergence (fun _ => CurvedNullToTensor.minkowskiMat (d := 4))
          (classicalWaveStressEnergy 1 one_pos f) e x = 0) := by
  sorry

theorem classicalWave_edgeCutting_witness :
    ∃ f : SchwartzSpace4,
      HasCompactSupport (f : PauliJordan.Position → ℝ) ∧
      f 0 ≠ 0 ∧
      ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      (∃ x : PauliJordan.Momentum,
        0 < classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0) ∧
      wedgeCoherentModularEnergy 1 one_pos f =
        2 * Real.pi *
          ∫ x : PauliJordan.Momentum,
            x 0 * classicalWaveStressEnergy 1 one_pos f (spacetimePoint 0 x) 0 0 := by
  sorry

theorem generalClassicalSolution_nonzero_initialField_witness :
    ∃ φ₀ : PauliJordan.SpatialSchwartz,
      HasCompactSupport (φ₀ : PauliJordan.Momentum → ℝ) ∧
      generalClassicalSolution 1 one_pos φ₀ 0 0 0 = 1 ∧
      deriv (fun t : ℝ => generalClassicalSolution 1 one_pos φ₀ 0 t 0) 0 = 0 := by
  sorry

theorem classicalWave_null_contraction_witness :
    ∃ f : SchwartzSpace4, ∃ x : MinkowskiSpace,
      let k : MinkowskiSpace := ![1, 1, 0, 0]
      k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0 ∧
      0 < k ⬝ᵥ (classicalWaveStressEnergy 1 one_pos f x *ᵥ k) := by
  sorry

end Witnesses

assert_pure_kernel spacetimePoint
assert_pure_kernel canonicalWaveScale
assert_pure_kernel classicalMassPotential
assert_pure_kernel classicalWaveFourier
assert_pure_kernel classicalWave
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel generalClassicalSolution
assert_pure_kernel pauliJordanWave
assert_pure_kernel massShellInverseEnergyMultiplier
assert_pure_kernel classicalWaveSliceZero
assert_pure_kernel classicalWaveTimeDerivSliceZero
assert_pure_kernel classicalWaveSlice
assert_pure_kernel classicalWaveTimeDerivSlice
assert_pure_kernel classicalWaveDerivSlice
assert_pure_kernel classicalWaveStressEnergySlice

end PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
