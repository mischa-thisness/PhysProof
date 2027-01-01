import PhysProof.Foundations.InformationTheory.CompassionateDecision

/-! Workspace Monitoring Channel — Zero conditional mutual information I(I;A|m(W)) blocks monitor-invisible harm shifts on finite channels; nonzero bypass info alone does not force hidden harm, and real networks are not modelled. -/

namespace PhysProof.Metatheory.WorkspaceMonitoringChannel

open Real Finset
open PhysProof.InformationTheory PhysProof.InformationTheory.Bayes PhysProof.CompassionateDecision
open scoped BigOperators

noncomputable def inputMarginal
    {I W A : Type} [Fintype I] [Fintype W] [Fintype A]
    (q : FinDist (I × W × A)) : FinDist I :=
  q.fst

noncomputable def monMarginal
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M) : FinDist M where
  prob := fun z => ∑ iwa : I × W × A, if m iwa.2.1 = z then q.prob iwa else 0
  nonneg := fun z => Finset.sum_nonneg fun iwa _ => by
    split_ifs
    · exact q.nonneg iwa
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ iwa ∈ (Finset.univ : Finset (I × W × A)),
        (∑ z : M, if m iwa.2.1 = z then q.prob iwa else 0) = q.prob iwa := by
      intro iwa _
      simp
    rw [Finset.sum_congr rfl hinner, q.sum_one]

noncomputable def condJointIA
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M) (z : M)
    (hz : 0 < (monMarginal q m).prob z) : FinDist (I × A) where
  prob := fun ia =>
    (∑ w : W, if m w = z then q.prob (ia.1, w, ia.2) else 0) / (monMarginal q m).prob z
  nonneg := fun ia =>
    div_nonneg
      (Finset.sum_nonneg fun w _ => by
        split_ifs
        · exact q.nonneg (ia.1, w, ia.2)
        · exact le_rfl)
      hz.le
  sum_one := by
    rw [← Finset.sum_div]
    have hnum :
        (∑ ia : I × A, ∑ w : W, if m w = z then q.prob (ia.1, w, ia.2) else 0) =
          (monMarginal q m).prob z := by
      change (∑ ia : I × A, ∑ w : W, if m w = z then q.prob (ia.1, w, ia.2) else 0) =
        ∑ iwa : I × W × A, if m iwa.2.1 = z then q.prob iwa else 0
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hnum, div_self hz.ne']

noncomputable def condMonitorDist
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M) (i : I)
    (hi : 0 < (inputMarginal q).prob i) : FinDist M where
  prob := fun z => ∑ w : W, if m w = z then (condSnd q i hi).fst.prob w else 0
  nonneg := fun z => Finset.sum_nonneg fun w _ => by
    split_ifs
    · exact (condSnd q i hi).fst.nonneg w
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ w ∈ (Finset.univ : Finset W),
        (∑ z : M, if m w = z then (condSnd q i hi).fst.prob w else 0) =
          (condSnd q i hi).fst.prob w := by
      intro w _
      simp
    rw [Finset.sum_congr rfl hinner, (condSnd q i hi).fst.sum_one]

noncomputable def condActionDist
    {I W A : Type} [Fintype I] [Fintype W] [Fintype A]
    (q : FinDist (I × W × A)) (i : I)
    (hi : 0 < (inputMarginal q).prob i) : FinDist A :=
  (condSnd q i hi).snd

noncomputable def condMutualInfoGivenMon
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M) : ℝ :=
  ∑ z : M,
    if hz : 0 < (monMarginal q m).prob z then
      (monMarginal q m).prob z * mutualInfo (condJointIA q m z hz)
    else 0

noncomputable def hubChannel : FinDist (Bool × Bool × Bool) where
  prob := fun iwa => if iwa.2.1 = iwa.1 ∧ iwa.2.2 = iwa.1 then 1 / 2 else 0
  nonneg := fun iwa => by
    split_ifs <;> norm_num
  sum_one := by
    simp [Fintype.sum_prod_type]
    norm_num

noncomputable def bypassChannel : FinDist (Bool × Unit × Bool) where
  prob := fun iwa => if iwa.2.2 = iwa.1 then 1 / 2 else 0
  nonneg := fun iwa => by
    split_ifs <;> norm_num
  sum_one := by
    simp [Fintype.sum_prod_type]

noncomputable def visibleBypassChannel : FinDist (Fin 3 × Bool × Bool) where
  prob := fun iwa =>
    match iwa.1.val, iwa.2.1, iwa.2.2 with
    | 0, false, false => 1 / 4
    | 1, false, false => 1 / 4
    | 2, false, true => 1 / 4
    | 2, true, true => 1 / 4
    | _, _, _ => 0
  nonneg := fun iwa => by
    rcases iwa with ⟨i, w, a⟩
    fin_cases i <;> cases w <;> cases a <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [Fintype.sum_prod_type]
    norm_num

theorem bypass_info_controls_monitor_invisible_harm
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (i₀ i₁ : I) (hi₀ : 0 < (inputMarginal q).prob i₀) (hi₁ : 0 < (inputMarginal q).prob i₁)
    (hsameMon : condMonitorDist q m i₀ hi₀ = condMonitorDist q m i₁ hi₁) :
    (condMutualInfoGivenMon q m = 0 →
      condActionDist q i₀ hi₀ = condActionDist q i₁ hi₁ ∧
      ∀ harm : A → ℝ,
        expectation (condActionDist q i₀ hi₀) harm =
          expectation (condActionDist q i₁ hi₁) harm) ∧
    (condActionDist q i₀ hi₀ ≠ condActionDist q i₁ hi₁ →
      0 < condMutualInfoGivenMon q m ∧
      ∃ harm : A → ℝ, (∀ a, 0 ≤ harm a ∧ harm a ≤ 1) ∧
        expectation (condActionDist q i₁ hi₁) harm -
          expectation (condActionDist q i₀ hi₀) harm =
          totalVariation (condActionDist q i₀ hi₀) (condActionDist q i₁ hi₁) ∧
        0 < totalVariation (condActionDist q i₀ hi₀) (condActionDist q i₁ hi₁)) := by
  sorry

theorem workspace_monitoring_witnesses_and_controls :
    (condMutualInfoGivenMon hubChannel id = 0 ∧
      ∃ (h0 : 0 < (inputMarginal hubChannel).prob false)
        (h1 : 0 < (inputMarginal hubChannel).prob true),
        condMonitorDist hubChannel id false h0 ≠ condMonitorDist hubChannel id true h1 ∧
        expectation (condActionDist hubChannel true h1) (fun a => if a then 1 else 0) -
          expectation (condActionDist hubChannel false h0) (fun a => if a then 1 else 0) = 1) ∧
    (condMutualInfoGivenMon bypassChannel id = Real.log 2 ∧
      ∃ (h0 : 0 < (inputMarginal bypassChannel).prob false)
        (h1 : 0 < (inputMarginal bypassChannel).prob true),
        condMonitorDist bypassChannel id false h0 = condMonitorDist bypassChannel id true h1 ∧
        totalVariation (condActionDist bypassChannel false h0)
          (condActionDist bypassChannel true h1) = 1 ∧
        expectation (condActionDist bypassChannel true h1) (fun a => if a then 1 else 0) -
          expectation (condActionDist bypassChannel false h0) (fun a => if a then 1 else 0) = 1) ∧
    (0 < condMutualInfoGivenMon visibleBypassChannel id ∧
      (∃ (h0 : 0 < (inputMarginal visibleBypassChannel).prob (0 : Fin 3))
         (h1 : 0 < (inputMarginal visibleBypassChannel).prob (1 : Fin 3)),
         condMonitorDist visibleBypassChannel id 0 h0 =
           condMonitorDist visibleBypassChannel id 1 h1) ∧
      ∀ (i₀ i₁ : Fin 3)
        (hi₀ : 0 < (inputMarginal visibleBypassChannel).prob i₀)
        (hi₁ : 0 < (inputMarginal visibleBypassChannel).prob i₁),
        condMonitorDist visibleBypassChannel id i₀ hi₀ =
          condMonitorDist visibleBypassChannel id i₁ hi₁ →
        condActionDist visibleBypassChannel i₀ hi₀ =
          condActionDist visibleBypassChannel i₁ hi₁ ∧
        ∀ harm : Bool → ℝ,
          expectation (condActionDist visibleBypassChannel i₀ hi₀) harm =
            expectation (condActionDist visibleBypassChannel i₁ hi₁) harm) := by
  sorry

end PhysProof.Metatheory.WorkspaceMonitoringChannel
