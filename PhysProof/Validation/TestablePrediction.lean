import PhysProof.Validation.Consistency
import PhysProof.Linter

/-! TestablePrediction Typeclass — Interval bounds, refutable `InequalityPrediction`, exact-rational `PointPrediction`, `LDL^T` chi-squared, and compositional SAVI e-process wealth. -/

set_option linter.style.longLine false
namespace PhysProof

class TestablePrediction (alpha : Type*) where
  theoreticalBound : Set ℝ
  measurement : Measurement

noncomputable def TestablePrediction.isConsistent
    {alpha : Type*} [inst : TestablePrediction alpha] : Prop :=
  inst.measurement.consistentWith inst.theoreticalBound

theorem TestablePrediction.falsify
    {alpha : Type*} [inst : TestablePrediction alpha]
    {T : Prop}
    (hTheory : T → TestablePrediction.isConsistent (alpha := alpha))
    (hViolation : ¬ TestablePrediction.isConsistent (alpha := alpha)) :
    ¬ T :=
  mt hTheory hViolation

structure InequalityPrediction where
  measurement : Measurement
  lowerBound : ℚ
  upperBound : ℚ
  boundValid : lowerBound ≤ upperBound
  theoreticalBound : Set ℝ
  boundEq : theoreticalBound = Set.Icc (lowerBound : ℝ) (upperBound : ℝ)
  slackFactor : ℚ
  slackFactor_nonneg : 0 ≤ slackFactor
  slackBoundValid : upperBound - lowerBound ≤ 2 * slackFactor * measurement.uncertainty
  refutable : ∃ x : ℝ, x ∉ theoreticalBound

noncomputable def InequalityPrediction.isConsistent (p : InequalityPrediction) : Prop :=
  p.measurement.consistentWith p.theoreticalBound

structure PointPrediction where
  measurement : Measurement
  predictedValue : ℚ
  predictedUncertainty : ℚ
  predictedUncertainty_nonneg : 0 ≤ predictedUncertainty
  predictedDimension : Dimension
  dimMatch : measurement.dimension = predictedDimension
  combinedVarPos : 0 < measurement.uncertainty ^ 2 + predictedUncertainty ^ 2

def PointPrediction.pullSq (p : PointPrediction) : ℚ :=
  (p.measurement.value - p.predictedValue) ^ 2 /
    (p.measurement.uncertainty ^ 2 + p.predictedUncertainty ^ 2)

def PointPrediction.consistentWithinSigma (p : PointPrediction) (k : ℚ) : Prop :=
  0 ≤ k ∧ p.pullSq ≤ k ^ 2

theorem PointPrediction.pullSq_nonneg (p : PointPrediction) :
    0 ≤ p.pullSq := by
  unfold PointPrediction.pullSq
  exact div_nonneg (sq_nonneg _) (le_of_lt p.combinedVarPos)

theorem PointPrediction.exact_match_pullSq_zero (p : PointPrediction)
    (hEq : p.measurement.value = p.predictedValue) :
    p.pullSq = 0 := by
  unfold PointPrediction.pullSq
  rw [hEq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]

theorem PointPrediction.rejected_of_gt_sigma (p : PointPrediction) (k : ℚ)
    (hgt : k ^ 2 < p.pullSq) :
    ¬ p.consistentWithinSigma k :=
  fun h => not_le.mpr hgt h.2

theorem PointPrediction.rejected_of_neg_sigma (p : PointPrediction) (k : ℚ)
    (hneg : k < 0) :
    ¬ p.consistentWithinSigma k :=
  fun h => not_le.mpr hneg h.1

def ldltChi2Aux : List ℚ → List ℚ → ℚ
  | [], _ => 0
  | _, [] => 0
  | y :: ys, dInv :: ds => dInv * y ^ 2 + ldltChi2Aux ys ds

theorem ldltChi2Aux_nonneg :
    ∀ (ys ds : List ℚ), (∀ d ∈ ds, 0 ≤ d) → 0 ≤ ldltChi2Aux ys ds
  | [], _, _ => le_refl 0
  | _ :: _, [], _ => le_refl 0
  | y :: ys, d :: ds, hpos => by
    unfold ldltChi2Aux
    have hd : 0 ≤ d := hpos d (List.Mem.head ds)
    have htail : 0 ≤ ldltChi2Aux ys ds :=
      ldltChi2Aux_nonneg ys ds (fun x hx => hpos x (List.Mem.tail d hx))
    exact add_nonneg (mul_nonneg hd (sq_nonneg y)) htail

structure CorrelatedChi2Test where
  whitenedResiduals : List ℚ
  diagInvPivots : List ℚ
  lenEq : whitenedResiduals.length = diagInvPivots.length
  dof : ℕ
  dof_pos : 0 < dof
  dof_le_len : dof ≤ whitenedResiduals.length
  pivots_nonneg : ∀ d ∈ diagInvPivots, 0 ≤ d

def CorrelatedChi2Test.chi2 (t : CorrelatedChi2Test) : ℚ :=
  ldltChi2Aux t.whitenedResiduals t.diagInvPivots

def CorrelatedChi2Test.chi2PerDof (t : CorrelatedChi2Test) : ℚ :=
  t.chi2 / (t.dof : ℚ)

theorem CorrelatedChi2Test.chi2_nonneg (t : CorrelatedChi2Test) :
    0 ≤ t.chi2 :=
  ldltChi2Aux_nonneg t.whitenedResiduals t.diagInvPivots t.pivots_nonneg

theorem CorrelatedChi2Test.chi2PerDof_nonneg (t : CorrelatedChi2Test) :
    0 ≤ t.chi2PerDof := by
  have hdof : (0 : ℚ) < (t.dof : ℚ) := Nat.cast_pos.mpr t.dof_pos
  exact div_nonneg t.chi2_nonneg (le_of_lt hdof)

def saviWealthProduct : List ℚ → ℚ
  | [] => 1
  | e :: es => e * saviWealthProduct es

theorem saviWealthProduct_nonneg :
    ∀ (es : List ℚ), (∀ e ∈ es, 0 ≤ e) → 0 ≤ saviWealthProduct es
  | [], _ => zero_le_one
  | e :: es, hpos => by
    unfold saviWealthProduct
    exact mul_nonneg (hpos e (List.Mem.head es))
      (saviWealthProduct_nonneg es (fun x hx => hpos x (List.Mem.tail e hx)))

theorem saviWealthProduct_append :
    ∀ (a b : List ℚ), saviWealthProduct (a ++ b) = saviWealthProduct a * saviWealthProduct b
  | [], b => by simp [saviWealthProduct]
  | e :: as, b => by
    simp only [List.cons_append, saviWealthProduct, saviWealthProduct_append as b, mul_assoc]

theorem saviWealthProduct_exceeds_thresh {es : List ℚ} {alpha : ℚ}
    (hAlpha : 0 < alpha) (hWealth : 1 / alpha ≤ saviWealthProduct es) :
    1 ≤ alpha * saviWealthProduct es := by
  have h1 := mul_le_mul_of_nonneg_left hWealth (le_of_lt hAlpha)
  have h2 : alpha * (1 / alpha) = 1 := mul_one_div_cancel (ne_of_gt hAlpha)
  rwa [h2] at h1

inductive ToyExperiment : Type

private def toyMeasurement : Measurement where
  experimentName := "toy"
  source := "test"
  doi := ""
  year := 2024
  value := 5
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

noncomputable instance : TestablePrediction ToyExperiment where
  theoreticalBound := Set.Icc 0 10
  measurement := toyMeasurement

example : TestablePrediction.isConsistent (alpha := ToyExperiment) := by
  change toyMeasurement.consistentWith (Set.Icc 0 10)
  apply Measurement.consistentWith_Icc
  · simp [toyMeasurement]
  · simp [toyMeasurement]; norm_num

assert_pure_kernel PointPrediction.pullSq_nonneg
assert_pure_kernel PointPrediction.exact_match_pullSq_zero
assert_pure_kernel PointPrediction.rejected_of_gt_sigma
assert_pure_kernel PointPrediction.rejected_of_neg_sigma
assert_pure_kernel ldltChi2Aux_nonneg
assert_pure_kernel CorrelatedChi2Test.chi2_nonneg
assert_pure_kernel CorrelatedChi2Test.chi2PerDof_nonneg
assert_pure_kernel saviWealthProduct_nonneg
assert_pure_kernel saviWealthProduct_append
assert_pure_kernel saviWealthProduct_exceeds_thresh

end PhysProof
