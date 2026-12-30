import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.QFT.FreeField.PauliJordanLocalEnergy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-! Null-Ray Wedge Energy Derivatives — Flat-4D S'(s) <= 0 under DEC and S''(s) = 2pi int T(k,k) for conserved tensors and Klein-Gordon waves with locally uniform slice decay; classical energy integral only, not Araki entropy. -/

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

theorem hasLocallyUniformSliceDecay_of_schwartzSlices
    {φ : MinkowskiSpace → ℝ} (hφ : HasLocallyUniformSchwartzSlices φ) :
    HasLocallyUniformSliceDecay φ := by
  sorry

theorem canonicalScalarStressEnergy_sliceDecay
    {M : ℝ} {φ : MinkowskiSpace → ℝ} (hφ : HasLocallyUniformSliceDecay φ) :
    HasLocallyUniformTensorSliceDecay (canonicalScalarStressEnergy M φ) := by
  sorry

theorem canonicalScalarStressEnergy_symm
    (M : ℝ) (φ : MinkowskiSpace → ℝ) (x : MinkowskiSpace) :
    (canonicalScalarStressEnergy M φ x)ᵀ = canonicalScalarStressEnergy M φ x := by
  sorry

theorem canonicalScalarStressEnergy_quad_null
    (M : ℝ) (φ : MinkowskiSpace → ℝ) (x k : MinkowskiSpace)
    (hk : quad minkowskiMat k k = 0) :
    quad (canonicalScalarStressEnergy M φ x) k k = (∑ a : Fin 4, k a * pd a φ x) ^ 2 := by
  sorry

theorem flatConserved_iff_divergence_zero
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} :
    FlatConserved T ↔
      ∀ (x : MinkowskiSpace) (ν : Fin 4),
        divergence (fun _ => minkowskiMat) T ν x = 0 := by
  sorry

theorem canonicalScalarStressEnergy_conserved
    {M : ℝ} {φ : MinkowskiSpace → ℝ} (hkg : IsKleinGordonSolution M φ) :
    FlatConserved (canonicalScalarStressEnergy M φ) := by
  sorry

theorem canonicalScalarStressEnergy_dominantEnergyCondition
    (M : ℝ) (φ : MinkowskiSpace → ℝ) :
    SatisfiesDominantEnergyCondition (canonicalScalarStressEnergy M φ) := by
  sorry

theorem isFutureCausal_lorentzAction
    (Λ : RestrictedLorentzGroup) {u : MinkowskiSpace} (hu : IsFutureCausal u) :
    IsFutureCausal (lorentzAction Λ u) := by
  sorry

theorem pullbackTensor_symm
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x) (z : MinkowskiSpace) :
    (pullbackTensor g T z)ᵀ = pullbackTensor g T z := by
  sorry

theorem pullbackTensor_conserved
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdiff : ∀ a b : Fin 4, Differentiable ℝ (fun x => T x a b))
    (hcons : FlatConserved T) :
    FlatConserved (pullbackTensor g T) := by
  sorry

theorem pullbackTensor_dominantEnergyCondition
    (g : PoincareGroup) {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hdec : SatisfiesDominantEnergyCondition T) :
    SatisfiesDominantEnergyCondition (pullbackTensor g T) := by
  sorry

theorem pullbackScalar_kleinGordon
    (g : PoincareGroup) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ) :
    IsKleinGordonSolution M (pullbackScalar g φ) := by
  sorry

theorem canonicalScalarStressEnergy_pullback
    (g : PoincareGroup) (M : ℝ) (φ : MinkowskiSpace → ℝ) :
    canonicalScalarStressEnergy M (pullbackScalar g φ) =
      pullbackTensor g (canonicalScalarStressEnergy M φ) := by
  sorry

theorem poincareWedgeEnergy_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincareWedgeEnergy g T s = nullRayWedgeEnergy (pullbackTensor g T) s := by
  sorry

theorem poincareWedgeEnergyFlux_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincareWedgeEnergyFlux g T s = nullRayWedgeEnergyFlux (pullbackTensor g T) s := by
  sorry

theorem poincarePlaneEnergyIntegral_eq_pullback
    (g : PoincareGroup) (T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    poincarePlaneEnergyIntegral g T s = nullRayPlaneEnergyIntegral (pullbackTensor g T) s := by
  sorry

theorem poincareWedgeEnergy_canonicalScalar_eq_pullback
    (g : PoincareGroup) (M : ℝ) (φ : MinkowskiSpace → ℝ) (s : ℝ) :
    poincareWedgeEnergy g (canonicalScalarStressEnergy M φ) s =
      nullRayWedgeEnergy (canonicalScalarStressEnergy M (pullbackScalar g φ)) s := by
  sorry

end StructuralProperties

section StandardWedgeDerivatives

theorem nullRayWedgeEnergy_hasDerivAt
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    HasDerivAt (nullRayWedgeEnergy T) (nullRayWedgeEnergyFlux T s) s := by
  sorry

theorem nullRayWedgeEnergy_hasSecondDerivAt
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (s : ℝ) :
    HasDerivAt (nullRayWedgeEnergyFlux T) (nullRayPlaneEnergyIntegral T s) s ∧
    HasDerivAt (deriv (nullRayWedgeEnergy T)) (nullRayPlaneEnergyIntegral T s) s ∧
    deriv (deriv (nullRayWedgeEnergy T)) s = nullRayPlaneEnergyIntegral T s := by
  sorry

theorem nullRayWedgeEnergyFlux_nonpos_of_dominantEnergyCondition
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hDOM : SatisfiesDominantEnergyCondition T)
    (s : ℝ) :
    nullRayWedgeEnergyFlux T s ≤ 0 := by
  sorry

theorem nullRayWedgeEnergy_antitone_of_dominantEnergyCondition
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay T)
    (hDOM : SatisfiesDominantEnergyCondition T) :
    Antitone (nullRayWedgeEnergy T) := by
  sorry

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
  sorry

theorem kleinGordon_nullRayWedgeEnergy_antitone
    {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay φ) :
    Antitone (nullRayWedgeEnergy (canonicalScalarStressEnergy M φ)) := by
  sorry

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
    0 ≤ nullRayPlaneEnergyIntegral T s := by
  sorry

end StandardWedgeDerivatives

section PoincareWedgeDerivatives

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
  sorry

theorem poincareWedgeEnergy_antitone_of_dominantEnergyCondition
    (g : PoincareGroup)
    {T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : ∀ x, (T x)ᵀ = T x)
    (hcons : FlatConserved T)
    (hdec : HasLocallyUniformTensorSliceDecay (pullbackTensor g T))
    (hDOM : SatisfiesDominantEnergyCondition T) :
    (∀ s : ℝ, poincareWedgeEnergyFlux g T s ≤ 0) ∧
    Antitone (poincareWedgeEnergy g T) := by
  sorry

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
  sorry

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
  sorry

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
    0 ≤ deriv (deriv S) s := by
  sorry

theorem kleinGordon_poincareCover_nullRay_antitone
    (g : PoincareCover) {M : ℝ} {φ : MinkowskiSpace → ℝ}
    (hkg : IsKleinGordonSolution M φ)
    (hdec : HasLocallyUniformSliceDecay (pullbackScalar (poincareCoverToGroup g) φ)) :
    Antitone (poincareWedgeEnergy (poincareCoverToGroup g) (canonicalScalarStressEnergy M φ)) := by
  sorry

end PoincareWedgeDerivatives

section ConcreteWitnessesAndControls

theorem pauliJordanField_isKleinGordon
    (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) :
    IsKleinGordonSolution (2 * Real.pi * m) (pauliJordanField m hm h) := by
  sorry

theorem pauliJordanField_poincare_schwartzSlices
    (m : ℝ) (hm : 0 < m) (h : PauliJordan.SpatialSchwartz) (g : PoincareGroup) :
    HasLocallyUniformSchwartzSlices (pullbackScalar g (pauliJordanField m hm h)) := by
  sorry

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
  sorry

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
  sorry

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

end PhysProof.Physics.QFT.FreeField.NullRayEntropyDerivative

end
