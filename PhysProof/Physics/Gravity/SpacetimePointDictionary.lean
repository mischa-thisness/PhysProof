import PhysProof.Physics.QFT.FreeField.PauliJordanLocalEnergy
import PhysProof.Physics.QFT.FreeField.PoissonMinkowskiCausalSet
import PhysProof.Foundations.Pregeometry.MyrheimMeyer4DSprinkling
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyMinkowskiFour
import PhysProof.Foundations.Pregeometry.AlexandrovZeeman
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Spacetime Point Dictionary — Linear measure-preserving maps among the five flat 4D spacetime types matching inner product, causal order, and flat scalar stress tensor; single flat chart only. -/

noncomputable section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace ContDiff

namespace PhysProof.SpacetimePointDictionary

open PhysProof.PauliJordan (Position Momentum ClassicalParameter SpatialSchwartz
  energyField fieldJet timeDirection spaceDirection localEnergy localFlux classicalPairing)
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional (Space3 Event4
  futureCone pastCone tipDiamond)
open PhysProof.MyrheimMeyer4DSprinkling (Precedes4 Chronological4 closedFutureCone)
open PhysProof.EinsteinFromClausius (Coordinates eta quad)
open PhysProof.CoordinateCurvature (pd raise divergence IsMetricOn)
open PhysProof.CurvedFieldConservation (scalarKinetic scalarStressEnergy covariantDalembertian)

section Equivalences

def positionToMinkowski : Position ≃L[ℝ] MinkowskiSpace :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def minkowskiToPosition : MinkowskiSpace ≃L[ℝ] Position :=
  positionToMinkowski.symm

def positionToClassical : Position ≃L[ℝ] ClassicalParameter :=
  massShellCoordinates

def minkowskiToClassical : MinkowskiSpace ≃L[ℝ] ClassicalParameter :=
  minkowskiToPosition.trans positionToClassical

def classicalToEvent4 : ClassicalParameter ≃L[ℝ] Event4 :=
  ContinuousLinearEquiv.refl ℝ (ℝ × EuclideanSpace ℝ (Fin 3))

def minkowskiToCoordinates : MinkowskiSpace ≃L[ℝ] Coordinates :=
  ContinuousLinearEquiv.refl ℝ (Fin 4 → ℝ)

def minkowskiToEvent4 : MinkowskiSpace ≃L[ℝ] Event4 :=
  minkowskiToClassical.trans classicalToEvent4

def positionToEvent4 : Position ≃L[ℝ] Event4 :=
  positionToClassical.trans classicalToEvent4

def positionToCoordinates : Position ≃L[ℝ] Coordinates :=
  positionToMinkowski.trans minkowskiToCoordinates

def classicalToCoordinates : ClassicalParameter ≃L[ℝ] Coordinates :=
  minkowskiToClassical.symm.trans minkowskiToCoordinates

def event4ToCoordinates : Event4 ≃L[ℝ] Coordinates :=
  minkowskiToEvent4.symm.trans minkowskiToCoordinates

theorem positionToMinkowski_apply (x : Position) :
    positionToMinkowski x = WithLp.ofLp x := rfl

theorem minkowskiToPosition_apply (x : MinkowskiSpace) :
    minkowskiToPosition x = WithLp.toLp 2 x := rfl

theorem positionToMinkowski_symm_eq :
    positionToMinkowski.symm = minkowskiToPosition := rfl

theorem minkowskiToClassical_fst (x : MinkowskiSpace) :
    (minkowskiToClassical x).1 = x 0 := rfl

theorem minkowskiToClassical_snd (x : MinkowskiSpace) (i : Fin 3) :
    (minkowskiToClassical x).2 i = x i.succ := rfl

theorem minkowskiToClassical_symm_zero (z : ClassicalParameter) :
    minkowskiToClassical.symm z 0 = z.1 := rfl

theorem minkowskiToClassical_symm_succ (z : ClassicalParameter) (i : Fin 3) :
    minkowskiToClassical.symm z i.succ = z.2 i := rfl

theorem classicalToEvent4_apply (z : ClassicalParameter) :
    classicalToEvent4 z = z := rfl

theorem minkowskiToCoordinates_apply (x : MinkowskiSpace) :
    minkowskiToCoordinates x = x := rfl

theorem classicalToCoordinates_zero (z : ClassicalParameter) :
    classicalToCoordinates z 0 = z.1 := rfl

theorem classicalToCoordinates_succ (z : ClassicalParameter) (i : Fin 3) :
    classicalToCoordinates z i.succ = z.2 i := rfl

theorem event4ToCoordinates_zero (z : Event4) :
    event4ToCoordinates z 0 = z.1 := rfl

theorem event4ToCoordinates_succ (z : Event4) (i : Fin 3) :
    event4ToCoordinates z i.succ = z.2 i := rfl

private theorem positionToMinkowski_single (μ : Fin 4) :
    positionToMinkowski (EuclideanSpace.single μ (1 : ℝ)) = Pi.single μ (1 : ℝ) := by
  funext ν
  change EuclideanSpace.single μ (1 : ℝ) ν = (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν
  fin_cases μ <;> fin_cases ν <;> simp

theorem minkowskiToClassical_single_zero :
    minkowskiToClassical (Pi.single (0 : Fin 4) (1 : ℝ)) = timeDirection := by
  refine Prod.ext (by simp only [minkowskiToClassical_fst, timeDirection, Pi.single_eq_same]) ?_
  ext i
  change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) _

theorem minkowskiToClassical_single_succ (i : Fin 3) :
    minkowskiToClassical (Pi.single i.succ (1 : ℝ)) = spaceDirection i := by
  refine Prod.ext ?_ ?_
  · change (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) 0 = 0
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
  · ext j
    change (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) j.succ = EuclideanSpace.single i (1 : ℝ) j
    fin_cases i <;> fin_cases j <;> simp

theorem positionToClassical_single_zero :
    positionToClassical (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = timeDirection := by
  change minkowskiToClassical (positionToMinkowski (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) =
    timeDirection
  rw [positionToMinkowski_single, minkowskiToClassical_single_zero]

theorem positionToClassical_single_succ (i : Fin 3) :
    positionToClassical (EuclideanSpace.single i.succ (1 : ℝ)) = spaceDirection i := by
  change minkowskiToClassical (positionToMinkowski (EuclideanSpace.single i.succ (1 : ℝ))) =
    spaceDirection i
  rw [positionToMinkowski_single, minkowskiToClassical_single_succ]

theorem minkowskiToClassical_eq_splitTime (x : MinkowskiSpace) :
    minkowskiToClassical x = Chronology.splitTime x := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

theorem minkowskiToClassical_symm_eq_splitTime_symm (z : ClassicalParameter) :
    minkowskiToClassical.symm z = Chronology.splitTime.symm z := by
  funext i
  fin_cases i <;> rfl

theorem positionToMinkowski_lorentzEuclidean (Λ : RestrictedLorentzGroup) (x : Position) :
    positionToMinkowski (PoincareFourierAction.lorentzEuclidean Λ x) =
      lorentzAction Λ (positionToMinkowski x) := rfl

theorem minkowskiToClassical_comp_positionToMinkowski (x : Position) :
    minkowskiToClassical (positionToMinkowski x) = positionToClassical x := rfl

theorem classicalToEvent4_comp_minkowskiToClassical (x : MinkowskiSpace) :
    classicalToEvent4 (minkowskiToClassical x) = minkowskiToEvent4 x := rfl

theorem event4ToCoordinates_comp_positionToEvent4 (x : Position) :
    event4ToCoordinates (positionToEvent4 x) = positionToCoordinates x := by
  funext i
  fin_cases i <;> rfl

theorem classicalToCoordinates_comp_minkowskiToClassical (x : MinkowskiSpace) :
    classicalToCoordinates (minkowskiToClassical x) = minkowskiToCoordinates x := by
  funext i
  fin_cases i <;> rfl

theorem event4ToCoordinates_comp_classicalToEvent4 (z : ClassicalParameter) :
    event4ToCoordinates (classicalToEvent4 z) = classicalToCoordinates z := rfl

end Equivalences

section MeasurePreserving

theorem positionToMinkowski_measurePreserving :
    MeasurePreserving positionToMinkowski volume volume :=
  PiLp.volume_preserving_ofLp (Fin 4)

theorem positionToMinkowski_symm_measurePreserving :
    MeasurePreserving positionToMinkowski.symm volume volume :=
  PiLp.volume_preserving_toLp (Fin 4)

theorem positionToClassical_measurePreserving :
    MeasurePreserving positionToClassical volume volume :=
  PauliJordan.massShellCoordinates_measurePreserving

theorem positionToClassical_symm_measurePreserving :
    MeasurePreserving positionToClassical.symm volume volume :=
  PauliJordan.massShellCoordinates_symm_measurePreserving

theorem minkowskiToClassical_measurePreserving :
    MeasurePreserving minkowskiToClassical volume volume :=
  positionToClassical_measurePreserving.comp positionToMinkowski_symm_measurePreserving

theorem minkowskiToClassical_symm_measurePreserving :
    MeasurePreserving minkowskiToClassical.symm volume volume :=
  positionToMinkowski_measurePreserving.comp positionToClassical_symm_measurePreserving

theorem classicalToEvent4_measurePreserving :
    MeasurePreserving classicalToEvent4 volume volume :=
  MeasurePreserving.id volume

theorem classicalToEvent4_symm_measurePreserving :
    MeasurePreserving classicalToEvent4.symm volume volume :=
  MeasurePreserving.id volume

theorem minkowskiToCoordinates_measurePreserving :
    MeasurePreserving minkowskiToCoordinates volume volume :=
  MeasurePreserving.id volume

theorem minkowskiToCoordinates_symm_measurePreserving :
    MeasurePreserving minkowskiToCoordinates.symm volume volume :=
  MeasurePreserving.id volume

theorem minkowskiToEvent4_measurePreserving :
    MeasurePreserving minkowskiToEvent4 volume volume :=
  classicalToEvent4_measurePreserving.comp minkowskiToClassical_measurePreserving

theorem minkowskiToEvent4_symm_measurePreserving :
    MeasurePreserving minkowskiToEvent4.symm volume volume :=
  minkowskiToClassical_symm_measurePreserving.comp classicalToEvent4_symm_measurePreserving

theorem positionToEvent4_measurePreserving :
    MeasurePreserving positionToEvent4 volume volume :=
  classicalToEvent4_measurePreserving.comp positionToClassical_measurePreserving

theorem positionToEvent4_symm_measurePreserving :
    MeasurePreserving positionToEvent4.symm volume volume :=
  positionToClassical_symm_measurePreserving.comp classicalToEvent4_symm_measurePreserving

theorem positionToCoordinates_measurePreserving :
    MeasurePreserving positionToCoordinates volume volume :=
  minkowskiToCoordinates_measurePreserving.comp positionToMinkowski_measurePreserving

theorem positionToCoordinates_symm_measurePreserving :
    MeasurePreserving positionToCoordinates.symm volume volume :=
  positionToMinkowski_symm_measurePreserving.comp minkowskiToCoordinates_symm_measurePreserving

theorem classicalToCoordinates_measurePreserving :
    MeasurePreserving classicalToCoordinates volume volume :=
  minkowskiToCoordinates_measurePreserving.comp minkowskiToClassical_symm_measurePreserving

theorem classicalToCoordinates_symm_measurePreserving :
    MeasurePreserving classicalToCoordinates.symm volume volume :=
  minkowskiToClassical_measurePreserving.comp minkowskiToCoordinates_symm_measurePreserving

theorem event4ToCoordinates_measurePreserving :
    MeasurePreserving event4ToCoordinates volume volume :=
  minkowskiToCoordinates_measurePreserving.comp minkowskiToEvent4_symm_measurePreserving

theorem event4ToCoordinates_symm_measurePreserving :
    MeasurePreserving event4ToCoordinates.symm volume volume :=
  minkowskiToEvent4_measurePreserving.comp minkowskiToCoordinates_symm_measurePreserving

end MeasurePreserving

section InnerProduct

def positionLorentzInner (u v : Position) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ

def splitLorentzInner (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(u.1 * v.1) + inner ℝ u.2 v.2

theorem eta_eq_minkowskiMetric : eta = PhysProof.minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eta, PhysProof.minkowskiMetric]

theorem minkowskiMat_eq_minkowskiMetric :
    CurvedNullToTensor.minkowskiMat (d := 4) = PhysProof.minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag,
      PhysProof.minkowskiMetric]

theorem minkowskiMat_eq_eta :
    CurvedNullToTensor.minkowskiMat (d := 4) = eta :=
  minkowskiMat_eq_minkowskiMetric.trans eta_eq_minkowskiMetric.symm

theorem eta_inv : eta⁻¹ = eta := by
  rw [eta_eq_minkowskiMetric]
  exact Matrix.inv_eq_right_inv minkowskiMetric_sq_eq_one

theorem eta_isMetricOn : IsMetricOn (fun _ : Coordinates => eta) Set.univ := by
  refine ⟨isOpen_univ, fun _ _ => contDiffOn_const, fun _ _ => ?_, fun _ _ => ?_⟩
  · rw [eta, Matrix.diagonal_transpose]
  · rw [eta, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num

theorem quad_eta_eq_lorentzInner (u v : Coordinates) :
    quad eta u v = lorentzInner u v := by
  rw [EinsteinFromClausius.quad_eta, lorentzInner_apply]
  simp only [Jacobson.minkowskiMetric]
  ring

theorem jacobson_minkowskiMetric_eq_lorentzInner (u v : Coordinates) :
    Jacobson.minkowskiMetric.toFun u v = lorentzInner u v := by
  rw [← EinsteinFromClausius.quad_eta, quad_eta_eq_lorentzInner]

theorem alexandrov_minkowskiInner_eq_lorentzInner (u v : MinkowskiSpace) :
    Pregeometry.AlexandrovZeeman.minkowskiInner u v = lorentzInner u v := by
  rw [Pregeometry.AlexandrovZeeman.minkowskiInner, lorentzInner_apply]
  have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [herase]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
  ring

theorem positionLorentzInner_eq_lorentzInner (u v : Position) :
    positionLorentzInner u v = lorentzInner (positionToMinkowski u) (positionToMinkowski v) := by
  rw [positionLorentzInner, lorentzInner_apply, Fin.sum_univ_three]
  change -(u 0 * v 0) + (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) =
    -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
  ring

theorem splitLorentzInner_eq_lorentzInner (u v : ClassicalParameter) :
    splitLorentzInner u v =
      lorentzInner (minkowskiToClassical.symm u) (minkowskiToClassical.symm v) := by
  rw [splitLorentzInner, lorentzInner_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change -(u.1 * v.1) + (v.2 0 * u.2 0 + v.2 1 * u.2 1 + v.2 2 * u.2 2) =
    -(u.1 * v.1) + u.2 0 * v.2 0 + u.2 1 * v.2 1 + u.2 2 * v.2 2
  ring

theorem splitLorentzInner_minkowskiToClassical (u v : MinkowskiSpace) :
    splitLorentzInner (minkowskiToClassical u) (minkowskiToClassical v) = lorentzInner u v := by
  rw [splitLorentzInner_eq_lorentzInner, minkowskiToClassical.symm_apply_apply,
    minkowskiToClassical.symm_apply_apply]

theorem splitLorentzInner_positionToClassical (u v : Position) :
    splitLorentzInner (positionToClassical u) (positionToClassical v) =
      positionLorentzInner u v := by
  rw [← minkowskiToClassical_comp_positionToMinkowski,
    ← minkowskiToClassical_comp_positionToMinkowski,
    splitLorentzInner_minkowskiToClassical, positionLorentzInner_eq_lorentzInner]

theorem splitLorentzInner_event4_eq_quad_eta (u v : Event4) :
    splitLorentzInner u v = quad eta (event4ToCoordinates u) (event4ToCoordinates v) := by
  rw [quad_eta_eq_lorentzInner]
  exact splitLorentzInner_eq_lorentzInner u v

theorem splitLorentzInner_classical_eq_quad_eta (u v : ClassicalParameter) :
    splitLorentzInner u v = quad eta (classicalToCoordinates u) (classicalToCoordinates v) := by
  rw [quad_eta_eq_lorentzInner]
  exact splitLorentzInner_eq_lorentzInner u v

theorem positionLorentzInner_eq_quad_eta (u v : Position) :
    positionLorentzInner u v = quad eta (positionToCoordinates u) (positionToCoordinates v) := by
  rw [quad_eta_eq_lorentzInner]
  exact positionLorentzInner_eq_lorentzInner u v

theorem splitLorentzInner_self (u : ℝ × EuclideanSpace ℝ (Fin 3)) :
    splitLorentzInner u u = ‖u.2‖ ^ 2 - u.1 ^ 2 := by
  rw [splitLorentzInner, real_inner_self_eq_norm_sq]
  ring

theorem splitLorentzInner_eq_classicalPairing_spaceReflect (u v : ClassicalParameter) :
    splitLorentzInner u v = classicalPairing (u.1, -u.2) v := by
  rw [splitLorentzInner, PauliJordan.classicalPairing_apply, inner_neg_left]
  ring

theorem positionLorentzInner_lorentzEuclidean (Λ : RestrictedLorentzGroup) (u v : Position) :
    positionLorentzInner (PoincareFourierAction.lorentzEuclidean Λ u)
        (PoincareFourierAction.lorentzEuclidean Λ v) =
      positionLorentzInner u v := by
  rw [positionLorentzInner_eq_lorentzInner, positionLorentzInner_eq_lorentzInner,
    positionToMinkowski_lorentzEuclidean, positionToMinkowski_lorentzEuclidean]
  unfold lorentzInner lorentzAction
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Λ.prop.1]

end InnerProduct

section CausalOrder

def coordinatesCausal (x y : Coordinates) : Prop :=
  x 0 ≤ y 0 ∧ quad eta (y - x) (y - x) ≤ 0

theorem alexandrov_causalPrecedes_iff_minkowskiPrecedes (x y : MinkowskiSpace) :
    Pregeometry.AlexandrovZeeman.CausalPrecedes x y ↔ MinkowskiPrecedes x y := by
  simp only [Pregeometry.AlexandrovZeeman.CausalPrecedes,
    Pregeometry.AlexandrovZeeman.minkowskiQuad,
    MinkowskiPrecedes, alexandrov_minkowskiInner_eq_lorentzInner]

theorem coordinatesCausal_iff_minkowskiPrecedes (x y : Coordinates) :
    coordinatesCausal x y ↔
      MinkowskiPrecedes (minkowskiToCoordinates.symm x) (minkowskiToCoordinates.symm y) := by
  simp only [coordinatesCausal, MinkowskiPrecedes, quad_eta_eq_lorentzInner]
  rfl

theorem position_precedes_iff_minkowskiPrecedes (x y : Position) :
    PoissonMinkowskiCausalSet.Precedes x y ↔
      MinkowskiPrecedes (positionToMinkowski x) (positionToMinkowski y) := Iff.rfl

theorem flatCausal_iff_minkowskiPrecedes (p q : ClassicalParameter) :
    Chronology.flatCausal p q ↔
      MinkowskiPrecedes (minkowskiToClassical.symm p) (minkowskiToClassical.symm q) := by
  unfold Chronology.flatCausal MinkowskiPrecedes
  rw [← map_sub, ← splitLorentzInner_eq_lorentzInner, splitLorentzInner_self]
  change ‖q.2 - p.2‖ ≤ q.1 - p.1 ↔ p.1 ≤ q.1 ∧ ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 ≤ 0
  have h0 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    by_contra h
    push Not at h
    nlinarith

theorem minkowskiPrecedes_iff_flatCausal (x y : MinkowskiSpace) :
    MinkowskiPrecedes x y ↔
      Chronology.flatCausal (minkowskiToClassical x) (minkowskiToClassical y) := by
  rw [flatCausal_iff_minkowskiPrecedes, minkowskiToClassical.symm_apply_apply,
    minkowskiToClassical.symm_apply_apply]

theorem precedes4_iff_minkowskiPrecedes (p q : Event4) :
    Precedes4 p q ↔
      MinkowskiPrecedes (minkowskiToEvent4.symm p) (minkowskiToEvent4.symm q) :=
  flatCausal_iff_minkowskiPrecedes p q

theorem precedes4_iff_position_precedes (x y : Position) :
    Precedes4 (positionToEvent4 x) (positionToEvent4 y) ↔
      PoissonMinkowskiCausalSet.Precedes x y := by
  rw [precedes4_iff_minkowskiPrecedes, position_precedes_iff_minkowskiPrecedes]
  have hx : minkowskiToEvent4.symm (positionToEvent4 x) = positionToMinkowski x :=
    event4ToCoordinates_comp_positionToEvent4 x
  have hy : minkowskiToEvent4.symm (positionToEvent4 y) = positionToMinkowski y :=
    event4ToCoordinates_comp_positionToEvent4 y
  rw [hx, hy]

theorem precedes4_iff_flatCausal (p q : ClassicalParameter) :
    Precedes4 (classicalToEvent4 p) (classicalToEvent4 q) ↔ Chronology.flatCausal p q := Iff.rfl

theorem precedes4_iff_coordinatesCausal (p q : Event4) :
    Precedes4 p q ↔ coordinatesCausal (event4ToCoordinates p) (event4ToCoordinates q) := by
  rw [precedes4_iff_minkowskiPrecedes, coordinatesCausal_iff_minkowskiPrecedes]
  rfl

theorem alexandrov_chronological_iff_minkowskiChronological (x y : MinkowskiSpace) :
    Pregeometry.AlexandrovZeeman.Chronological x y ↔ LCQFT.MinkowskiChronological x y := by
  simp only [Pregeometry.AlexandrovZeeman.Chronological,
    Pregeometry.AlexandrovZeeman.minkowskiQuad,
    LCQFT.MinkowskiChronological, alexandrov_minkowskiInner_eq_lorentzInner]

theorem chronological4_iff_minkowskiChronological (p q : Event4) :
    Chronological4 p q ↔
      LCQFT.MinkowskiChronological (minkowskiToEvent4.symm p) (minkowskiToEvent4.symm q) := by
  unfold Chronological4 LCQFT.MinkowskiChronological
  change ‖q.2 - p.2‖ < q.1 - p.1 ↔
    minkowskiToClassical.symm p 0 < minkowskiToClassical.symm q 0 ∧
      lorentzInner (minkowskiToClassical.symm q - minkowskiToClassical.symm p)
        (minkowskiToClassical.symm q - minkowskiToClassical.symm p) < 0
  rw [← map_sub, ← splitLorentzInner_eq_lorentzInner, splitLorentzInner_self]
  change ‖q.2 - p.2‖ < q.1 - p.1 ↔ p.1 < q.1 ∧ ‖q.2 - p.2‖ ^ 2 - (q.1 - p.1) ^ 2 < 0
  have h0 : 0 ≤ ‖q.2 - p.2‖ := norm_nonneg _
  constructor
  · intro h
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    by_contra h
    push Not at h
    nlinarith

theorem mem_futureCone_iff_minkowskiChronological (z : Event4) :
    z ∈ futureCone ↔ LCQFT.MinkowskiChronological 0 (minkowskiToEvent4.symm z) := by
  simpa only [futureCone, mem_ofPred_eq, Chronological4, Prod.fst_zero, Prod.snd_zero, sub_zero,
    map_zero] using chronological4_iff_minkowskiChronological (0 : Event4) z

theorem mem_pastCone_iff_minkowskiChronological (z : Event4) :
    z ∈ pastCone ↔ LCQFT.MinkowskiChronological (minkowskiToEvent4.symm z) 0 := by
  simpa only [pastCone, mem_ofPred_eq, Chronological4, Prod.fst_zero, Prod.snd_zero, zero_sub,
    norm_neg, map_zero] using chronological4_iff_minkowskiChronological z (0 : Event4)

theorem mem_closedFutureCone_iff_minkowskiPrecedes (z : Event4) :
    z ∈ closedFutureCone ↔ MinkowskiPrecedes 0 (minkowskiToEvent4.symm z) := by
  simpa only [closedFutureCone, mem_ofPred_eq, Precedes4, Prod.fst_zero, Prod.snd_zero, sub_zero,
    map_zero] using precedes4_iff_minkowskiPrecedes (0 : Event4) z

theorem mem_tipDiamond_iff (p z : Event4) :
    z ∈ tipDiamond p ↔
      LCQFT.MinkowskiChronological 0 (minkowskiToEvent4.symm z) ∧
        LCQFT.MinkowskiChronological (minkowskiToEvent4.symm z) (minkowskiToEvent4.symm p) := by
  have h2 : p - z ∈ futureCone ↔
      LCQFT.MinkowskiChronological (minkowskiToEvent4.symm z) (minkowskiToEvent4.symm p) := by
    simpa only [futureCone, mem_ofPred_eq, Chronological4, Prod.fst_sub, Prod.snd_sub] using
      chronological4_iff_minkowskiChronological z p
  simp only [tipDiamond, mem_ofPred_eq]
  rw [mem_futureCone_iff_minkowskiChronological, h2]

theorem mem_position_diamond_iff (x y z : Position) :
    z ∈ PoissonMinkowskiCausalSet.diamond x y ↔
      Precedes4 (positionToEvent4 x) (positionToEvent4 z) ∧
        Precedes4 (positionToEvent4 z) (positionToEvent4 y) := by
  simp only [PoissonMinkowskiCausalSet.diamond, mem_ofPred_eq, precedes4_iff_position_precedes]

end CausalOrder

section StressTensor

def pullbackToCoordinates (φ : ClassicalParameter → ℝ) : Coordinates → ℝ :=
  fun x => φ (minkowskiToClassical x)

def pullbackToPosition (φ : ClassicalParameter → ℝ) : Position → ℝ :=
  fun x => φ (positionToClassical x)

def freeMassPotential (M : ℝ) (u : ℝ) : ℝ :=
  M ^ 2 * u ^ 2 / 2

def pauliJordanFieldOnCoords (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz) : Coordinates → ℝ :=
  pullbackToCoordinates (energyField m hm h)

def pauliJordanStressEnergy (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz) :
    Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy (fun _ => eta) (pauliJordanFieldOnCoords m hm h)
    (freeMassPotential (2 * Real.pi * m))

private theorem fderiv_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (φ : F → ℝ) (x v : E) :
    fderiv ℝ (fun y => φ (e y)) x v = fderiv ℝ φ (e x) (e v) := by
  by_cases h : DifferentiableAt ℝ φ (e x)
  · have hd : HasFDerivAt (fun y => φ (e y))
        ((fderiv ℝ φ (e x)).comp e.toContinuousLinearMap) x :=
      h.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv]
    rfl
  · have hnot : ¬ DifferentiableAt ℝ (fun y => φ (e y)) x := by
      intro hcomp
      have hcomp' : DifferentiableAt ℝ (fun y => φ (e y)) (e.symm (e x)) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcomp
      have hφ : DifferentiableAt ℝ (fun z => φ (e (e.symm z))) (e x) :=
        hcomp'.comp (e x) e.symm.toContinuousLinearMap.differentiableAt
      have heq : (fun z => φ (e (e.symm z))) = φ := funext fun z => by simp
      rw [heq] at hφ
      exact h hφ
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hnot]
    rfl

private theorem scalarKinetic_eta (ψ : Coordinates → ℝ) (y : Coordinates) :
    scalarKinetic (fun _ => eta) ψ y = 1 / 2 * ∑ c : Fin 4, eta c c * pd c ψ y ^ 2 := by
  unfold scalarKinetic
  rw [eta_inv]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · ring
  · intro d _ hdc
    simp [eta, hdc.symm]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

theorem fderiv_pullbackToCoordinates (φ : ClassicalParameter → ℝ) (x v : Coordinates) :
    fderiv ℝ (pullbackToCoordinates φ) x v =
      fderiv ℝ φ (minkowskiToClassical x) (minkowskiToClassical v) :=
  fderiv_comp_cle minkowskiToClassical φ x v

theorem pd_zero_pullbackToCoordinates (φ : ClassicalParameter → ℝ) (x : Coordinates) :
    pd 0 (pullbackToCoordinates φ) x =
      fderiv ℝ φ (minkowskiToClassical x) timeDirection := by
  rw [pd, fderiv_pullbackToCoordinates, minkowskiToClassical_single_zero]

theorem pd_succ_pullbackToCoordinates (φ : ClassicalParameter → ℝ) (x : Coordinates)
    (i : Fin 3) :
    pd i.succ (pullbackToCoordinates φ) x =
      fderiv ℝ φ (minkowskiToClassical x) (spaceDirection i) := by
  rw [pd, fderiv_pullbackToCoordinates, minkowskiToClassical_single_succ]

theorem fderiv_pullbackToPosition_zero (φ : ClassicalParameter → ℝ) (x : Position) :
    fderiv ℝ (pullbackToPosition φ) x (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      fderiv ℝ φ (positionToClassical x) timeDirection := by
  unfold pullbackToPosition
  rw [fderiv_comp_cle positionToClassical φ x, positionToClassical_single_zero]

theorem fderiv_pullbackToPosition_succ (φ : ClassicalParameter → ℝ) (x : Position)
    (i : Fin 3) :
    fderiv ℝ (pullbackToPosition φ) x (EuclideanSpace.single i.succ (1 : ℝ)) =
      fderiv ℝ φ (positionToClassical x) (spaceDirection i) := by
  unfold pullbackToPosition
  rw [fderiv_comp_cle positionToClassical φ x, positionToClassical_single_succ]

theorem fderiv_pullbackToPosition_eq_pd (φ : ClassicalParameter → ℝ) (x : Position)
    (μ : Fin 4) :
    fderiv ℝ (pullbackToPosition φ) x (EuclideanSpace.single μ (1 : ℝ)) =
      pd μ (pullbackToCoordinates φ) (positionToCoordinates x) := by
  unfold pullbackToPosition
  rw [fderiv_comp_cle positionToClassical φ x, pd, fderiv_pullbackToCoordinates]
  have h1 : minkowskiToClassical (positionToCoordinates x) = positionToClassical x := rfl
  have h2 : minkowskiToClassical (Pi.single μ (1 : ℝ)) =
      positionToClassical (EuclideanSpace.single μ (1 : ℝ)) := by
    rw [← minkowskiToClassical_comp_positionToMinkowski, positionToMinkowski_single]
  rw [h1, h2]

theorem scalarStressEnergy_eta_eq_minkowskiMat (φ : Coordinates → ℝ) (V : ℝ → ℝ)
    (x : Coordinates) :
    scalarStressEnergy (fun _ => eta) φ V x =
      scalarStressEnergy (fun _ => CurvedNullToTensor.minkowskiMat (d := 4)) φ V x := by
  rw [minkowskiMat_eq_eta]

theorem scalarStressEnergy_eta_eq_minkowskiMetric (φ : MinkowskiSpace → ℝ) (V : ℝ → ℝ)
    (x : MinkowskiSpace) :
    scalarStressEnergy (fun _ => eta) φ V (minkowskiToCoordinates x) =
      scalarStressEnergy (fun _ => PhysProof.minkowskiMetric) φ V x := by
  rw [eta_eq_minkowskiMetric]
  rfl

theorem scalarStressEnergy_eta_eq_position_fderiv (φ : Position → ℝ) (V : ℝ → ℝ)
    (x : Position) (a b : Fin 4) :
    scalarStressEnergy (fun _ => eta) (fun y => φ (minkowskiToPosition y)) V
        (positionToCoordinates x) a b =
      fderiv ℝ φ x (EuclideanSpace.single a (1 : ℝ)) *
          fderiv ℝ φ x (EuclideanSpace.single b (1 : ℝ)) -
        eta a b *
          (1 / 2 * (∑ c : Fin 4, eta c c * fderiv ℝ φ x (EuclideanSpace.single c (1 : ℝ)) ^ 2) +
            V (φ x)) := by
  have hpd : ∀ μ : Fin 4,
      pd μ (fun y => φ (minkowskiToPosition y)) (positionToCoordinates x) =
        fderiv ℝ φ x (EuclideanSpace.single μ (1 : ℝ)) := by
    intro μ
    rw [pd, fderiv_comp_cle minkowskiToPosition φ (positionToCoordinates x)]
    have hx : minkowskiToPosition (positionToCoordinates x) = x := rfl
    have hv : minkowskiToPosition (Pi.single μ (1 : ℝ)) = EuclideanSpace.single μ (1 : ℝ) := by
      apply positionToMinkowski.injective
      rw [positionToMinkowski_single]
      rfl
    rw [hx, hv]
  simp only [scalarStressEnergy, Matrix.of_apply, scalarKinetic_eta, hpd]
  rfl

theorem scalarStressEnergy_eta_zero_zero (φ : ClassicalParameter → ℝ) (V : ℝ → ℝ)
    (x : Coordinates) :
    scalarStressEnergy (fun _ => eta) (pullbackToCoordinates φ) V x 0 0 =
      (fderiv ℝ φ (minkowskiToClassical x) timeDirection ^ 2 +
        ∑ i : Fin 3, fderiv ℝ φ (minkowskiToClassical x) (spaceDirection i) ^ 2) / 2 +
        V (φ (minkowskiToClassical x)) := by
  simp only [scalarStressEnergy, Matrix.of_apply, scalarKinetic_eta, Fin.sum_univ_succ,
    pd_zero_pullbackToCoordinates, pd_succ_pullbackToCoordinates, pullbackToCoordinates]
  have h00 : eta 0 0 = -1 := by simp [eta]
  have hss : ∀ i : Fin 3, eta i.succ i.succ = 1 := fun i => by
    fin_cases i <;> simp [eta]
  simp only [h00, hss, one_mul]
  ring

theorem scalarStressEnergy_eta_zero_succ (φ : ClassicalParameter → ℝ) (V : ℝ → ℝ)
    (x : Coordinates) (i : Fin 3) :
    scalarStressEnergy (fun _ => eta) (pullbackToCoordinates φ) V x 0 i.succ =
      fderiv ℝ φ (minkowskiToClassical x) timeDirection *
        fderiv ℝ φ (minkowskiToClassical x) (spaceDirection i) := by
  simp only [scalarStressEnergy, Matrix.of_apply, pd_zero_pullbackToCoordinates,
    pd_succ_pullbackToCoordinates]
  have h0s : eta 0 i.succ = 0 := by
    fin_cases i <;> simp [eta]
  rw [h0s, zero_mul, sub_zero]

theorem scalarStressEnergy_eta_succ_zero (φ : ClassicalParameter → ℝ) (V : ℝ → ℝ)
    (x : Coordinates) (i : Fin 3) :
    scalarStressEnergy (fun _ => eta) (pullbackToCoordinates φ) V x i.succ 0 =
      fderiv ℝ φ (minkowskiToClassical x) timeDirection *
        fderiv ℝ φ (minkowskiToClassical x) (spaceDirection i) := by
  simp only [scalarStressEnergy, Matrix.of_apply, pd_zero_pullbackToCoordinates,
    pd_succ_pullbackToCoordinates]
  have hs0 : eta i.succ 0 = 0 := by
    fin_cases i <;> simp [eta]
  rw [hs0, zero_mul, sub_zero, mul_comm]

theorem scalarStressEnergy_eta_succ_succ (φ : ClassicalParameter → ℝ) (V : ℝ → ℝ)
    (x : Coordinates) (i j : Fin 3) :
    scalarStressEnergy (fun _ => eta) (pullbackToCoordinates φ) V x i.succ j.succ =
      fderiv ℝ φ (minkowskiToClassical x) (spaceDirection i) *
        fderiv ℝ φ (minkowskiToClassical x) (spaceDirection j) -
        (if i = j then (1 : ℝ) else 0) *
          ((-(fderiv ℝ φ (minkowskiToClassical x) timeDirection ^ 2) +
            ∑ k : Fin 3, fderiv ℝ φ (minkowskiToClassical x) (spaceDirection k) ^ 2) / 2 +
            V (φ (minkowskiToClassical x))) := by
  simp only [scalarStressEnergy, Matrix.of_apply, scalarKinetic_eta, Fin.sum_univ_succ,
    pd_zero_pullbackToCoordinates, pd_succ_pullbackToCoordinates, pullbackToCoordinates]
  have h00 : eta 0 0 = -1 := by simp [eta]
  have hss : ∀ k : Fin 3, eta k.succ k.succ = 1 := fun k => by
    fin_cases k <;> simp [eta]
  have hij : eta i.succ j.succ = if i = j then (1 : ℝ) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [eta]
  simp only [h00, hss, hij, one_mul]
  ring

theorem quad_scalarStressEnergy_eta_null (φ : ClassicalParameter → ℝ) (V : ℝ → ℝ)
    (x k : Coordinates) (hk : quad eta k k = 0) :
    quad (scalarStressEnergy (fun _ => eta) (pullbackToCoordinates φ) V x) k k =
      fderiv ℝ φ (minkowskiToClassical x) (minkowskiToClassical k) ^ 2 := by
  have hlin : (∑ a : Fin 4, k a * pd a (pullbackToCoordinates φ) x) =
      fderiv ℝ (pullbackToCoordinates φ) x k := by
    have hk_decomp : k = ∑ a : Fin 4, k a • (Pi.single a (1 : ℝ) : Coordinates) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hk_decomp, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, pd]
  rw [← fderiv_pullbackToCoordinates, ← hlin]
  unfold quad at hk ⊢
  unfold scalarStressEnergy
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hk ⊢
  have hexp : (∑ a : Fin 4, k a * ∑ b : Fin 4,
      (pd a (pullbackToCoordinates φ) x * pd b (pullbackToCoordinates φ) x -
        eta a b * (scalarKinetic (fun _ => eta) (pullbackToCoordinates φ) x +
          V (pullbackToCoordinates φ x))) * k b) =
      (∑ a : Fin 4, k a * pd a (pullbackToCoordinates φ) x) ^ 2 -
        (scalarKinetic (fun _ => eta) (pullbackToCoordinates φ) x +
          V (pullbackToCoordinates φ x)) *
          (∑ a : Fin 4, k a * ∑ b : Fin 4, eta a b * k b) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hexp, hk, mul_zero, sub_zero]

theorem pauliJordanStressEnergy_zero_zero (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) :
    pauliJordanStressEnergy m hm h x 0 0 =
      localEnergy m hm h (minkowskiToClassical x) := by
  rw [pauliJordanStressEnergy, pauliJordanFieldOnCoords, scalarStressEnergy_eta_zero_zero,
    freeMassPotential, localEnergy]
  simp only [fieldJet]
  ring

theorem pauliJordanStressEnergy_zero_succ (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) (i : Fin 3) :
    pauliJordanStressEnergy m hm h x 0 i.succ =
      -localFlux m hm h (minkowskiToClassical x) i := by
  rw [pauliJordanStressEnergy, pauliJordanFieldOnCoords, scalarStressEnergy_eta_zero_succ,
    PauliJordan.localFlux_apply]
  simp only [fieldJet]
  ring

theorem pauliJordanStressEnergy_succ_zero (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) (i : Fin 3) :
    pauliJordanStressEnergy m hm h x i.succ 0 =
      -localFlux m hm h (minkowskiToClassical x) i := by
  rw [pauliJordanStressEnergy, pauliJordanFieldOnCoords, scalarStressEnergy_eta_succ_zero,
    PauliJordan.localFlux_apply]
  simp only [fieldJet]
  ring

private theorem raise_eta_apply (T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Coordinates) (a b : Fin 4) :
    raise (fun _ => eta) T x a b = eta a a * T x a b := by
  unfold raise
  rw [eta_inv, Matrix.mul_apply, Finset.sum_eq_single a]
  · intro c _ hca
    simp [eta, hca.symm]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem raise_pauliJordanStressEnergy_zero_zero (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) :
    raise (fun _ => eta) (pauliJordanStressEnergy m hm h) x 0 0 =
      -localEnergy m hm h (minkowskiToClassical x) := by
  rw [raise_eta_apply, pauliJordanStressEnergy_zero_zero]
  have h00 : eta 0 0 = -1 := by simp [eta]
  rw [h00]
  ring

theorem raise_pauliJordanStressEnergy_zero_succ (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) (i : Fin 3) :
    raise (fun _ => eta) (pauliJordanStressEnergy m hm h) x 0 i.succ =
      localFlux m hm h (minkowskiToClassical x) i := by
  rw [raise_eta_apply, pauliJordanStressEnergy_zero_succ]
  have h00 : eta 0 0 = -1 := by simp [eta]
  rw [h00]
  ring

theorem raise_pauliJordanStressEnergy_succ_zero (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) (i : Fin 3) :
    raise (fun _ => eta) (pauliJordanStressEnergy m hm h) x i.succ 0 =
      -localFlux m hm h (minkowskiToClassical x) i := by
  rw [raise_eta_apply, pauliJordanStressEnergy_succ_zero]
  have hss : eta i.succ i.succ = 1 := by
    fin_cases i <;> simp [eta]
  rw [hss, one_mul]

theorem pauliJordan_covariantDalembertian_eq (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) :
    covariantDalembertian (fun _ => eta) (pauliJordanFieldOnCoords m hm h) x =
      deriv (freeMassPotential (2 * Real.pi * m)) (pauliJordanFieldOnCoords m hm h x) := by
  have hchris : ∀ c a b,
      CoordinateCurvature.christoffel (fun _ : Coordinates => eta) c a b x = 0 := by
    intro c a b
    simp [CoordinateCurvature.christoffel, CoordinateCurvature.pd_const]
  have hpd0 : pd 0 (pauliJordanFieldOnCoords m hm h) =
      pullbackToCoordinates (fieldJet m hm h timeDirection) :=
    funext fun y => pd_zero_pullbackToCoordinates (energyField m hm h) y
  have hpds : ∀ i : Fin 3, pd i.succ (pauliJordanFieldOnCoords m hm h) =
      pullbackToCoordinates (fieldJet m hm h (spaceDirection i)) :=
    fun i => funext fun y => pd_succ_pullbackToCoordinates (energyField m hm h) y i
  have hderivV : ∀ u : ℝ,
      deriv (freeMassPotential (2 * Real.pi * m)) u = (2 * Real.pi * m) ^ 2 * u := by
    intro u
    have hd : HasDerivAt (freeMassPotential (2 * Real.pi * m))
        ((2 * Real.pi * m) ^ 2 * ((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
      ((hasDerivAt_pow 2 u).const_mul ((2 * Real.pi * m) ^ 2)).div_const 2
    rw [hd.deriv]
    norm_num
    ring
  unfold covariantDalembertian
  simp only [hchris, zero_mul, Finset.sum_const_zero, sub_zero, eta_inv]
  have hdiag : ∀ a : Fin 4,
      (∑ b : Fin 4, eta a b * pd a (pd b (pauliJordanFieldOnCoords m hm h)) x) =
        eta a a * pd a (pd a (pauliJordanFieldOnCoords m hm h)) x := by
    intro a
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      simp [eta, hba.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hdiag]
  rw [Fin.sum_univ_succ]
  have h00 : eta 0 0 = -1 := by simp [eta]
  have hss : ∀ i : Fin 3, eta i.succ i.succ = 1 := fun i => by
    fin_cases i <;> simp [eta]
  simp only [h00, hss, one_mul, neg_one_mul]
  rw [hpd0, pd_zero_pullbackToCoordinates, PauliJordan.fderiv_fieldJet]
  have hsum : (∑ i : Fin 3, pd i.succ (pd i.succ (pauliJordanFieldOnCoords m hm h)) x) =
      ∑ i : Fin 3, PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
        (spaceDirection i) (spaceDirection i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpds i, pd_succ_pullbackToCoordinates, PauliJordan.fderiv_fieldJet]
  rw [hsum, hderivV]
  have hkg := PauliJordan.fieldHessian_kleinGordon m hm h (minkowskiToClassical x)
  change -PauliJordan.fieldHessian m hm h (minkowskiToClassical x) timeDirection timeDirection +
      ∑ i : Fin 3, PauliJordan.fieldHessian m hm h (minkowskiToClassical x)
        (spaceDirection i) (spaceDirection i) =
    (2 * Real.pi * m) ^ 2 * energyField m hm h (minkowskiToClassical x)
  linarith

theorem pauliJordanStressEnergy_conserved (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x : Coordinates) (e : Fin 4) :
    divergence (fun _ => eta) (pauliJordanStressEnergy m hm h) e x = 0 := by
  have hφ : ContDiffOn ℝ ∞ (pauliJordanFieldOnCoords m hm h) Set.univ :=
    ((PauliJordan.contDiff_energyField m hm h).comp minkowskiToClassical.contDiff).contDiffOn
  have hV : ContDiff ℝ ∞ (freeMassPotential (2 * Real.pi * m)) :=
    (contDiff_const.mul (contDiff_id.pow 2)).div_const 2
  exact CurvedFieldConservation.scalarStressEnergy_conserved_on_shell eta_isMetricOn hφ hV
    (fun y _ => pauliJordan_covariantDalembertian_eq m hm h y) x (mem_univ x) e

theorem pauliJordanStressEnergy_quad_null (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x k : Coordinates) (hk : quad eta k k = 0) :
    quad (pauliJordanStressEnergy m hm h x) k k =
      fieldJet m hm h (minkowskiToClassical k) (minkowskiToClassical x) ^ 2 :=
  quad_scalarStressEnergy_eta_null (energyField m hm h) (freeMassPotential (2 * Real.pi * m)) x k hk

theorem pauliJordanStressEnergy_quad_null_nonneg (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz)
    (x k : Coordinates) (hk : quad eta k k = 0) :
    0 ≤ quad (pauliJordanStressEnergy m hm h x) k k := by
  rw [pauliJordanStressEnergy_quad_null m hm h x k hk]
  exact sq_nonneg _

end StressTensor

section Witnesses

theorem timelike_pair_all_five_types_witness :
    let x : MinkowskiSpace := 0
    let y : MinkowskiSpace := ![2, 1, 0, 0]
    lorentzInner (y - x) (y - x) = -3 ∧
    positionLorentzInner (minkowskiToPosition (y - x)) (minkowskiToPosition (y - x)) = -3 ∧
    splitLorentzInner (minkowskiToClassical (y - x)) (minkowskiToClassical (y - x)) = -3 ∧
    quad eta (minkowskiToCoordinates (y - x)) (minkowskiToCoordinates (y - x)) = -3 ∧
    MinkowskiPrecedes x y ∧
    PoissonMinkowskiCausalSet.Precedes (minkowskiToPosition x) (minkowskiToPosition y) ∧
    Chronology.flatCausal (minkowskiToClassical x) (minkowskiToClassical y) ∧
    Precedes4 (minkowskiToEvent4 x) (minkowskiToEvent4 y) ∧
    coordinatesCausal (minkowskiToCoordinates x) (minkowskiToCoordinates y) := by
  intro x y
  have hinner : lorentzInner (y - x) (y - x) = -3 := by
    rw [lorentzInner_apply]
    simp only [x, y, Pi.sub_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
    norm_num
  have hprec : MinkowskiPrecedes x y := by
    refine ⟨?_, ?_⟩
    · simp [x, y]
    · rw [hinner]
      norm_num
  refine ⟨hinner, ?_, ?_, ?_, hprec, ?_, ?_, ?_, ?_⟩
  · rw [positionLorentzInner_eq_lorentzInner]
    simpa only [positionToMinkowski_apply, minkowskiToPosition_apply] using hinner
  · rw [splitLorentzInner_minkowskiToClassical]
    exact hinner
  · rw [quad_eta_eq_lorentzInner]
    exact hinner
  · rw [position_precedes_iff_minkowskiPrecedes]
    exact hprec
  · exact (minkowskiPrecedes_iff_flatCausal x y).mp hprec
  · rw [precedes4_iff_minkowskiPrecedes]
    simpa only [minkowskiToEvent4.symm_apply_apply] using hprec
  · exact (coordinatesCausal_iff_minkowskiPrecedes x y).mpr hprec

theorem spacelike_pair_non_causal_control :
    let x : MinkowskiSpace := 0
    let y : MinkowskiSpace := ![1, 2, 0, 0]
    lorentzInner (y - x) (y - x) = 3 ∧
    ¬ MinkowskiPrecedes x y ∧
    ¬ PoissonMinkowskiCausalSet.Precedes (minkowskiToPosition x) (minkowskiToPosition y) ∧
    ¬ Chronology.flatCausal (minkowskiToClassical x) (minkowskiToClassical y) ∧
    ¬ Precedes4 (minkowskiToEvent4 x) (minkowskiToEvent4 y) ∧
    ¬ coordinatesCausal (minkowskiToCoordinates x) (minkowskiToCoordinates y) := by
  intro x y
  have hinner : lorentzInner (y - x) (y - x) = 3 := by
    rw [lorentzInner_apply]
    simp only [x, y, Pi.sub_apply, Pi.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
    norm_num
  have hnot : ¬ MinkowskiPrecedes x y := fun h => by
    have h2 := h.2
    linarith
  refine ⟨hinner, hnot, ?_, ?_, ?_, ?_⟩
  · rw [position_precedes_iff_minkowskiPrecedes]
    exact hnot
  · rw [← minkowskiPrecedes_iff_flatCausal]
    exact hnot
  · rw [precedes4_iff_minkowskiPrecedes]
    simpa only [minkowskiToEvent4.symm_apply_apply] using hnot
  · rw [coordinatesCausal_iff_minkowskiPrecedes]
    exact hnot

theorem pauliJordanStressEnergy_compact_positive_witness :
    ∃ h : SpatialSchwartz, HasCompactSupport (h : Momentum → ℝ) ∧
      quad eta ![1, 1, 0, 0] ![1, 1, 0, 0] = 0 ∧
      0 < pauliJordanStressEnergy 1 one_pos h 0 0 0 ∧
      (∀ e : Fin 4, divergence (fun _ => eta) (pauliJordanStressEnergy 1 one_pos h) e 0 = 0) ∧
      0 < quad (pauliJordanStressEnergy 1 one_pos h 0) ![1, 1, 0, 0] ![1, 1, 0, 0] := by
  obtain ⟨h, hc, hv⟩ := PauliJordan.classicalSolution_compact_nonzero 1 one_pos
  have hnull : quad eta (![1, 1, 0, 0] : Coordinates) ![1, 1, 0, 0] = 0 := by
    rw [quad_eta_eq_lorentzInner, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
    norm_num
  have hzero : minkowskiToClassical (0 : Coordinates) = (0, 0) := map_zero minkowskiToClassical
  have hj : fieldJet 1 one_pos h timeDirection (0, 0) = 2 * Real.pi :=
    (PauliJordan.hasDerivAt_energyField_time 1 one_pos h 0 0).deriv.symm.trans hv
  have hsp0 : fieldJet 1 one_pos h (spaceDirection 0) (0, 0) = 0 := by
    have hg : (fun y : Momentum => energyField 1 one_pos h (0, y)) = fun _ => 0 :=
      funext fun y => PauliJordan.classicalSolution_zero 1 one_pos h y
    have hd := ((PauliJordan.contDiff_energyField 1 one_pos h).differentiable
      (by simp) (0, 0)).hasFDerivAt.comp (0 : Momentum)
      ((hasFDerivAt_const (0 : ℝ) (0 : Momentum)).prodMk (hasFDerivAt_id (0 : Momentum)))
    have hval := congrArg (fun L : Momentum →L[ℝ] ℝ => L (EuclideanSpace.single (0 : Fin 3) 1))
      hd.fderiv
    change fderiv ℝ (fun y : Momentum => energyField 1 one_pos h (0, y)) 0
        (EuclideanSpace.single (0 : Fin 3) 1) =
      fieldJet 1 one_pos h (spaceDirection 0) (0, 0) at hval
    have h0 : fderiv ℝ (fun _ : Momentum => (0 : ℝ)) 0 = 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : Momentum)).fderiv
    rw [hg, h0] at hval
    exact hval.symm
  have hdir : minkowskiToClassical (![1, 1, 0, 0] : Coordinates) =
      timeDirection + spaceDirection 0 := by
    refine Prod.ext
      (by simp only [minkowskiToClassical_fst, Prod.fst_add, timeDirection, spaceDirection,
        Matrix.cons_val_zero, add_zero]) ?_
    ext i
    change (![1, 1, 0, 0] : Coordinates) i.succ =
      (0 : Momentum) i + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) i
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  refine ⟨h, hc, hnull, ?_, fun e => pauliJordanStressEnergy_conserved 1 one_pos h 0 e, ?_⟩
  · rw [pauliJordanStressEnergy_zero_zero, hzero, PauliJordan.localEnergy_eq_norm, hj]
    positivity
  · rw [pauliJordanStressEnergy_quad_null 1 one_pos h 0 ![1, 1, 0, 0] hnull, hzero, hdir]
    have hadd : fieldJet 1 one_pos h (timeDirection + spaceDirection 0) (0, 0) =
        fieldJet 1 one_pos h timeDirection (0, 0) +
          fieldJet 1 one_pos h (spaceDirection 0) (0, 0) :=
      map_add (fderiv ℝ (energyField 1 one_pos h) (0, 0)) timeDirection (spaceDirection 0)
    rw [hadd, hj, hsp0, add_zero]
    positivity

end Witnesses

assert_pure_kernel minkowskiToClassical_eq_splitTime
assert_pure_kernel positionToMinkowski_lorentzEuclidean
assert_pure_kernel positionToMinkowski_measurePreserving
assert_pure_kernel positionToClassical_measurePreserving
assert_pure_kernel minkowskiToClassical_measurePreserving
assert_pure_kernel classicalToEvent4_measurePreserving
assert_pure_kernel minkowskiToCoordinates_measurePreserving
assert_pure_kernel minkowskiToEvent4_measurePreserving
assert_pure_kernel positionToEvent4_measurePreserving
assert_pure_kernel positionToCoordinates_measurePreserving
assert_pure_kernel classicalToCoordinates_measurePreserving
assert_pure_kernel event4ToCoordinates_measurePreserving
assert_pure_kernel eta_eq_minkowskiMetric
assert_pure_kernel minkowskiMat_eq_minkowskiMetric
assert_pure_kernel eta_isMetricOn
assert_pure_kernel quad_eta_eq_lorentzInner
assert_pure_kernel jacobson_minkowskiMetric_eq_lorentzInner
assert_pure_kernel alexandrov_minkowskiInner_eq_lorentzInner
assert_pure_kernel positionLorentzInner_eq_lorentzInner
assert_pure_kernel splitLorentzInner_eq_lorentzInner
assert_pure_kernel splitLorentzInner_event4_eq_quad_eta
assert_pure_kernel splitLorentzInner_eq_classicalPairing_spaceReflect
assert_pure_kernel positionLorentzInner_lorentzEuclidean
assert_pure_kernel alexandrov_causalPrecedes_iff_minkowskiPrecedes
assert_pure_kernel coordinatesCausal_iff_minkowskiPrecedes
assert_pure_kernel position_precedes_iff_minkowskiPrecedes
assert_pure_kernel flatCausal_iff_minkowskiPrecedes
assert_pure_kernel precedes4_iff_minkowskiPrecedes
assert_pure_kernel precedes4_iff_position_precedes
assert_pure_kernel precedes4_iff_coordinatesCausal
assert_pure_kernel alexandrov_chronological_iff_minkowskiChronological
assert_pure_kernel chronological4_iff_minkowskiChronological
assert_pure_kernel mem_futureCone_iff_minkowskiChronological
assert_pure_kernel mem_pastCone_iff_minkowskiChronological
assert_pure_kernel mem_closedFutureCone_iff_minkowskiPrecedes
assert_pure_kernel mem_tipDiamond_iff
assert_pure_kernel mem_position_diamond_iff
assert_pure_kernel fderiv_pullbackToCoordinates
assert_pure_kernel fderiv_pullbackToPosition_eq_pd
assert_pure_kernel scalarStressEnergy_eta_eq_minkowskiMat
assert_pure_kernel scalarStressEnergy_eta_eq_minkowskiMetric
assert_pure_kernel scalarStressEnergy_eta_eq_position_fderiv
assert_pure_kernel scalarStressEnergy_eta_zero_zero
assert_pure_kernel scalarStressEnergy_eta_zero_succ
assert_pure_kernel scalarStressEnergy_eta_succ_zero
assert_pure_kernel scalarStressEnergy_eta_succ_succ
assert_pure_kernel quad_scalarStressEnergy_eta_null
assert_pure_kernel pauliJordanStressEnergy_zero_zero
assert_pure_kernel pauliJordanStressEnergy_zero_succ
assert_pure_kernel pauliJordanStressEnergy_succ_zero
assert_pure_kernel raise_pauliJordanStressEnergy_zero_zero
assert_pure_kernel raise_pauliJordanStressEnergy_zero_succ
assert_pure_kernel raise_pauliJordanStressEnergy_succ_zero
assert_pure_kernel pauliJordan_covariantDalembertian_eq
assert_pure_kernel pauliJordanStressEnergy_conserved
assert_pure_kernel pauliJordanStressEnergy_quad_null
assert_pure_kernel pauliJordanStressEnergy_quad_null_nonneg
assert_pure_kernel timelike_pair_all_five_types_witness
assert_pure_kernel spacelike_pair_non_causal_control
assert_pure_kernel pauliJordanStressEnergy_compact_positive_witness

assert_statement_coupled minkowskiToClassical_eq_splitTime [Chronology.splitTime]
assert_statement_coupled positionToMinkowski_lorentzEuclidean
  [PoincareFourierAction.lorentzEuclidean, lorentzAction]
assert_statement_coupled positionToMinkowski_measurePreserving [MeasureTheory.MeasurePreserving]
assert_statement_coupled minkowskiToClassical_measurePreserving [MeasureTheory.MeasurePreserving]
assert_statement_coupled event4ToCoordinates_measurePreserving [MeasureTheory.MeasurePreserving]
assert_statement_coupled eta_eq_minkowskiMetric
  [EinsteinFromClausius.eta, PhysProof.minkowskiMetric]
assert_statement_coupled minkowskiMat_eq_minkowskiMetric
  [CurvedNullToTensor.minkowskiMat, PhysProof.minkowskiMetric]
assert_statement_coupled quad_eta_eq_lorentzInner
  [EinsteinFromClausius.quad, EinsteinFromClausius.eta, lorentzInner]
assert_statement_coupled jacobson_minkowskiMetric_eq_lorentzInner
  [Jacobson.minkowskiMetric, lorentzInner]
assert_statement_coupled alexandrov_minkowskiInner_eq_lorentzInner
  [Pregeometry.AlexandrovZeeman.minkowskiInner, lorentzInner]
assert_statement_coupled splitLorentzInner_event4_eq_quad_eta
  [EinsteinFromClausius.quad, EinsteinFromClausius.eta]
assert_statement_coupled splitLorentzInner_eq_classicalPairing_spaceReflect
  [PauliJordan.classicalPairing]
assert_statement_coupled positionLorentzInner_lorentzEuclidean
  [PoincareFourierAction.lorentzEuclidean]
assert_statement_coupled alexandrov_causalPrecedes_iff_minkowskiPrecedes
  [Pregeometry.AlexandrovZeeman.CausalPrecedes, MinkowskiPrecedes]
assert_statement_coupled position_precedes_iff_minkowskiPrecedes
  [PoissonMinkowskiCausalSet.Precedes, MinkowskiPrecedes]
assert_statement_coupled flatCausal_iff_minkowskiPrecedes
  [Chronology.flatCausal, MinkowskiPrecedes]
assert_statement_coupled precedes4_iff_minkowskiPrecedes
  [MyrheimMeyer4DSprinkling.Precedes4, MinkowskiPrecedes]
assert_statement_coupled precedes4_iff_position_precedes
  [MyrheimMeyer4DSprinkling.Precedes4, PoissonMinkowskiCausalSet.Precedes]
assert_statement_coupled precedes4_iff_coordinatesCausal
  [MyrheimMeyer4DSprinkling.Precedes4, EinsteinFromClausius.quad]
assert_statement_coupled chronological4_iff_minkowskiChronological
  [MyrheimMeyer4DSprinkling.Chronological4, LCQFT.MinkowskiChronological]
assert_statement_coupled mem_futureCone_iff_minkowskiChronological
  [Pregeometry.BenincasaDowkerFourDimensional.futureCone, LCQFT.MinkowskiChronological]
assert_statement_coupled mem_tipDiamond_iff
  [Pregeometry.BenincasaDowkerFourDimensional.tipDiamond, LCQFT.MinkowskiChronological]
assert_statement_coupled mem_position_diamond_iff
  [PoissonMinkowskiCausalSet.diamond, MyrheimMeyer4DSprinkling.Precedes4]
assert_statement_coupled scalarStressEnergy_eta_eq_minkowskiMat
  [CurvedFieldConservation.scalarStressEnergy, EinsteinFromClausius.eta,
    CurvedNullToTensor.minkowskiMat]
assert_statement_coupled quad_scalarStressEnergy_eta_null
  [EinsteinFromClausius.quad, CurvedFieldConservation.scalarStressEnergy, EinsteinFromClausius.eta]
assert_statement_coupled pauliJordanStressEnergy_zero_zero
  [pauliJordanStressEnergy, PauliJordan.localEnergy]
assert_statement_coupled pauliJordanStressEnergy_zero_succ
  [pauliJordanStressEnergy, PauliJordan.localFlux]
assert_statement_coupled pauliJordan_covariantDalembertian_eq
  [CurvedFieldConservation.covariantDalembertian, pauliJordanFieldOnCoords]
assert_statement_coupled pauliJordanStressEnergy_conserved
  [CoordinateCurvature.divergence, pauliJordanStressEnergy]
assert_statement_coupled pauliJordanStressEnergy_quad_null
  [EinsteinFromClausius.quad, pauliJordanStressEnergy, PauliJordan.fieldJet]
assert_statement_coupled timelike_pair_all_five_types_witness
  [lorentzInner, MinkowskiPrecedes, PoissonMinkowskiCausalSet.Precedes,
    Chronology.flatCausal, MyrheimMeyer4DSprinkling.Precedes4]
assert_statement_coupled spacelike_pair_non_causal_control
  [lorentzInner, MinkowskiPrecedes, PoissonMinkowskiCausalSet.Precedes,
    Chronology.flatCausal, MyrheimMeyer4DSprinkling.Precedes4]
assert_statement_coupled pauliJordanStressEnergy_compact_positive_witness
  [CoordinateCurvature.divergence, pauliJordanStressEnergy, EinsteinFromClausius.quad]

end PhysProof.SpacetimePointDictionary
