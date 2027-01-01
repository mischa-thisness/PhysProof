import PhysProof.Foundations.InformationTheory.CompassionateDecision
import PhysProof.Foundations.Metatheory.StatementCoupling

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

private lemma condMutualInfoGivenMon_nonneg
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M) :
    0 ≤ condMutualInfoGivenMon q m := by
  unfold condMutualInfoGivenMon
  refine Finset.sum_nonneg fun z _ => ?_
  split_ifs with hz
  · exact mul_nonneg hz.le (mutualInfo_nonneg _)
  · exact le_rfl

private lemma condJointIA_indep_of_condMutualInfoGivenMon_eq_zero
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (h0 : condMutualInfoGivenMon q m = 0)
    (z : M) (hz : 0 < (monMarginal q m).prob z) :
    condJointIA q m z hz =
      (condJointIA q m z hz).fst.prod (condJointIA q m z hz).snd := by
  have hnn : ∀ z' ∈ (Finset.univ : Finset M),
      0 ≤ if hz' : 0 < (monMarginal q m).prob z' then
        (monMarginal q m).prob z' * mutualInfo (condJointIA q m z' hz')
      else 0 := by
    intro z' _
    split_ifs with hz'
    · exact mul_nonneg hz'.le (mutualInfo_nonneg _)
    · exact le_rfl
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 z (Finset.mem_univ z)
  simp only [hz, ↓reduceDIte] at hterm
  have hmi : mutualInfo (condJointIA q m z hz) = 0 := by
    rcases mul_eq_zero.mp hterm with hmz | hmi
    · exact absurd hmz hz.ne'
    · exact hmi
  exact (mutualInfo_eq_zero_iff_indep _).mp hmi

private lemma mul_condMonitorDist_prob_eq_mul_condJointIA_fst_prob
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (i : I) (hi : 0 < (inputMarginal q).prob i)
    (z : M) (hz : 0 < (monMarginal q m).prob z) :
    (inputMarginal q).prob i * (condMonitorDist q m i hi).prob z =
      (monMarginal q m).prob z * (condJointIA q m z hz).fst.prob i := by
  have hlhs :
      (inputMarginal q).prob i * (condMonitorDist q m i hi).prob z =
        ∑ w : W, if m w = z then ∑ a : A, q.prob (i, w, a) else 0 := by
    change q.fst.prob i *
        (∑ w : W, if m w = z then ∑ a : A, q.prob (i, w, a) / q.fst.prob i else 0) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact mul_div_cancel₀ _ hi.ne'
    · rw [mul_zero]
  have hrhs :
      (monMarginal q m).prob z * (condJointIA q m z hz).fst.prob i =
        ∑ w : W, if m w = z then ∑ a : A, q.prob (i, w, a) else 0 := by
    change (monMarginal q m).prob z *
        (∑ a : A, (∑ w : W, if m w = z then q.prob (i, w, a) else 0) /
          (monMarginal q m).prob z) = _
    rw [Finset.mul_sum]
    have hcancel :
        (∑ a : A, (monMarginal q m).prob z *
          ((∑ w : W, if m w = z then q.prob (i, w, a) else 0) /
            (monMarginal q m).prob z)) =
        ∑ a : A, ∑ w : W, if m w = z then q.prob (i, w, a) else 0 :=
      Finset.sum_congr rfl fun a _ => mul_div_cancel₀ _ hz.ne'
    rw [hcancel, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hlhs, hrhs]

private lemma mul_condActionDist_prob_eq_sum_slice
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (i : I) (hi : 0 < (inputMarginal q).prob i) (a : A) :
    (inputMarginal q).prob i * (condActionDist q i hi).prob a =
      ∑ z : M, ∑ w : W, if m w = z then q.prob (i, w, a) else 0 := by
  have hlhs :
      (inputMarginal q).prob i * (condActionDist q i hi).prob a =
        ∑ w : W, q.prob (i, w, a) := by
    change q.fst.prob i * (∑ w : W, q.prob (i, w, a) / q.fst.prob i) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => mul_div_cancel₀ _ hi.ne'
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

private lemma slice_eq_zero_of_monMarginal_not_pos
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (z : M) (hz : ¬ 0 < (monMarginal q m).prob z) (i : I) (a : A) :
    (∑ w : W, if m w = z then q.prob (i, w, a) else 0) = 0 := by
  have hmz : (monMarginal q m).prob z = 0 :=
    le_antisymm (not_lt.mp hz) ((monMarginal q m).nonneg z)
  have hnn : ∀ iwa ∈ (Finset.univ : Finset (I × W × A)),
      0 ≤ if m iwa.2.1 = z then q.prob iwa else 0 := by
    intro iwa _
    split_ifs
    · exact q.nonneg iwa
    · exact le_rfl
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hmz
  refine Finset.sum_eq_zero fun w _ => ?_
  exact hall (i, w, a) (Finset.mem_univ (i, w, a))

private lemma condActionDist_eq_of_condMutualInfoGivenMon_eq_zero
    {I W M A : Type} [Fintype I] [Fintype W] [Fintype M] [Fintype A] [DecidableEq M]
    (q : FinDist (I × W × A)) (m : W → M)
    (i₀ i₁ : I) (hi₀ : 0 < (inputMarginal q).prob i₀) (hi₁ : 0 < (inputMarginal q).prob i₁)
    (hsameMon : condMonitorDist q m i₀ hi₀ = condMonitorDist q m i₁ hi₁)
    (h0 : condMutualInfoGivenMon q m = 0) :
    condActionDist q i₀ hi₀ = condActionDist q i₁ hi₁ := by
  have hdecomp : ∀ (i : I) (hi : 0 < (inputMarginal q).prob i) (a : A),
      (condActionDist q i hi).prob a =
        ∑ z : M, if hz : 0 < (monMarginal q m).prob z then
          (condMonitorDist q m i hi).prob z * (condJointIA q m z hz).snd.prob a
        else 0 := by
    intro i hi a
    apply mul_left_cancel₀ hi.ne'
    rw [mul_condActionDist_prob_eq_sum_slice q m i hi a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < (monMarginal q m).prob z
    · simp only [hz, ↓reduceDIte]
      rw [← mul_assoc,
        mul_condMonitorDist_prob_eq_mul_condJointIA_fst_prob q m i hi z hz, mul_assoc]
      have hind := condJointIA_indep_of_condMutualInfoGivenMon_eq_zero q m h0 z hz
      have hcell := congrArg (fun d : FinDist (I × A) => d.prob (i, a)) hind
      rw [FinDist.prod_prob] at hcell
      rw [← hcell]
      change (∑ w : W, if m w = z then q.prob (i, w, a) else 0) =
        (monMarginal q m).prob z *
          ((∑ w : W, if m w = z then q.prob (i, w, a) else 0) / (monMarginal q m).prob z)
      rw [mul_div_cancel₀ _ hz.ne']
    · simp only [hz, ↓reduceDIte, mul_zero]
      exact slice_eq_zero_of_monMarginal_not_pos q m z hz i a
  refine FinDist.ext fun a => ?_
  rw [hdecomp i₀ hi₀ a, hdecomp i₁ hi₁ a, hsameMon]

private lemma exists_harm_achieving_totalVariation
    {A : Type} [Fintype A] (p₀ p₁ : FinDist A) (hne : p₀ ≠ p₁) :
    ∃ harm : A → ℝ, (∀ a, 0 ≤ harm a ∧ harm a ≤ 1) ∧
      expectation p₁ harm - expectation p₀ harm = totalVariation p₀ p₁ ∧
      0 < totalVariation p₀ p₁ := by
  classical
  refine ⟨fun a => if p₀.prob a ≤ p₁.prob a then 1 else 0, ?_, ?_, ?_⟩
  · intro a
    dsimp only
    split_ifs <;> norm_num
  · have hsum0 : ∑ a : A, (p₁.prob a - p₀.prob a) = 0 := by
      rw [Finset.sum_sub_distrib, p₁.sum_one, p₀.sum_one, sub_self]
    have hpt : ∀ a ∈ (Finset.univ : Finset A),
        2 * ((p₁.prob a - p₀.prob a) * (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0)) -
          (p₁.prob a - p₀.prob a) = |p₀.prob a - p₁.prob a| := by
      intro a _
      split_ifs with hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [abs_of_pos (sub_pos.mpr (not_le.mp hle))]
        ring
    have h2 : 2 * (expectation p₁ (fun a => if p₀.prob a ≤ p₁.prob a then 1 else 0) -
          expectation p₀ (fun a => if p₀.prob a ≤ p₁.prob a then 1 else 0)) =
        ∑ a : A, |p₀.prob a - p₁.prob a| := by
      unfold expectation
      rw [← Finset.sum_sub_distrib]
      have hfactor : ∑ a : A,
          (p₁.prob a * (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0) -
            p₀.prob a * (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0)) =
          ∑ a : A, (p₁.prob a - p₀.prob a) *
            (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor, Finset.mul_sum]
      calc ∑ a : A, 2 * ((p₁.prob a - p₀.prob a) *
              (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0))
          = ∑ a : A, (2 * ((p₁.prob a - p₀.prob a) *
              (if p₀.prob a ≤ p₁.prob a then (1 : ℝ) else 0)) - (p₁.prob a - p₀.prob a)) := by
            rw [Finset.sum_sub_distrib, hsum0, sub_zero]
        _ = ∑ a : A, |p₀.prob a - p₁.prob a| := Finset.sum_congr rfl hpt
    unfold totalVariation
    linarith
  · have hex : ∃ a : A, p₀.prob a ≠ p₁.prob a := by
      by_contra hall
      push Not at hall
      exact hne (FinDist.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hpos : 0 < |p₀.prob a - p₁.prob a| := abs_pos.mpr (sub_ne_zero.mpr ha)
    have hle : |p₀.prob a - p₁.prob a| ≤ ∑ x : A, |p₀.prob x - p₁.prob x| :=
      Finset.single_le_sum (f := fun x : A => |p₀.prob x - p₁.prob x|)
        (fun x _ => abs_nonneg _) (Finset.mem_univ a)
    unfold totalVariation
    linarith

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
  constructor
  · intro h0
    have hact := condActionDist_eq_of_condMutualInfoGivenMon_eq_zero
      q m i₀ i₁ hi₀ hi₁ hsameMon h0
    exact ⟨hact, fun harm => by rw [hact]⟩
  · intro hne
    refine ⟨?_, exists_harm_achieving_totalVariation _ _ hne⟩
    refine lt_of_le_of_ne (condMutualInfoGivenMon_nonneg q m) fun h0 => ?_
    exact hne (condActionDist_eq_of_condMutualInfoGivenMon_eq_zero
      q m i₀ i₁ hi₀ hi₁ hsameMon h0.symm)

private lemma hubChannel_input_prob (b : Bool) :
    (inputMarginal hubChannel).prob b = 1 / 2 := by
  cases b <;> simp [inputMarginal, FinDist.fst_prob, hubChannel, Fintype.sum_prod_type]

private lemma hubChannel_mon_prob (z : Bool) :
    (monMarginal hubChannel id).prob z = 1 / 2 := by
  cases z <;> simp [monMarginal, hubChannel, Fintype.sum_prod_type]

private lemma hubChannel_condJointIA (z : Bool) (hz : 0 < (monMarginal hubChannel id).prob z) :
    condJointIA hubChannel id z hz = (dirac z).prod (dirac z) := by
  refine FinDist.ext fun ia => ?_
  rcases ia with ⟨i, a⟩
  change (∑ w : Bool, if w = z then hubChannel.prob (i, w, a) else 0) /
      (monMarginal hubChannel id).prob z = (dirac z).prob i * (dirac z).prob a
  rw [hubChannel_mon_prob z]
  cases z <;> cases i <;> cases a <;> simp [hubChannel, dirac_prob]

private lemma bypassChannel_input_prob (b : Bool) :
    (inputMarginal bypassChannel).prob b = 1 / 2 := by
  cases b <;> simp [inputMarginal, FinDist.fst_prob, bypassChannel, Fintype.sum_prod_type]

private lemma bypassChannel_mon_prob :
    (monMarginal bypassChannel id).prob () = 1 := by
  simp [monMarginal, bypassChannel, Fintype.sum_prod_type]

private lemma bypassChannel_condJointIA (hz : 0 < (monMarginal bypassChannel id).prob ()) :
    condJointIA bypassChannel id () hz = reveal (uniformDist Bool) := by
  refine FinDist.ext fun ia => ?_
  rcases ia with ⟨i, a⟩
  change (∑ w : Unit, if w = () then bypassChannel.prob (i, w, a) else 0) /
      (monMarginal bypassChannel id).prob () = (reveal (uniformDist Bool)).prob (i, a)
  rw [bypassChannel_mon_prob, reveal_prob]
  cases i <;> cases a <;> simp [bypassChannel, uniformDist]

private lemma bypassChannel_condActionDist_prob (i : Bool)
    (hi : 0 < (inputMarginal bypassChannel).prob i) (a : Bool) :
    (condActionDist bypassChannel i hi).prob a = if a = i then 1 else 0 := by
  change ∑ w : Unit, bypassChannel.prob (i, w, a) / (inputMarginal bypassChannel).prob i = _
  rw [bypassChannel_input_prob i]
  cases i <;> cases a <;> simp [bypassChannel]

private lemma visibleBypassChannel_input_prob (i : Fin 3) :
    (inputMarginal visibleBypassChannel).prob i = if i = 2 then 1 / 2 else 1 / 4 := by
  fin_cases i
  · simp [inputMarginal, FinDist.fst_prob, visibleBypassChannel, Fintype.sum_prod_type]
  · simp [inputMarginal, FinDist.fst_prob, visibleBypassChannel, Fintype.sum_prod_type]
  · simp [inputMarginal, FinDist.fst_prob, visibleBypassChannel, Fintype.sum_prod_type]
    norm_num

private lemma visibleBypassChannel_mon_prob_false :
    (monMarginal visibleBypassChannel id).prob false = 3 / 4 := by
  change (∑ iwa : Fin 3 × Bool × Bool,
      if iwa.2.1 = false then visibleBypassChannel.prob iwa else 0) = 3 / 4
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [visibleBypassChannel, Fintype.sum_prod_type]
  norm_num

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma visibleBypassChannel_condMonitorDist_prob (i : Fin 3)
    (hi : 0 < (inputMarginal visibleBypassChannel).prob i) (z : Bool) :
    (condMonitorDist visibleBypassChannel id i hi).prob z =
      if i = 2 then 1 / 2 else if z = false then 1 else 0 := by
  change ∑ w : Bool,
      (if w = z then ∑ a : Bool,
        visibleBypassChannel.prob (i, w, a) / (inputMarginal visibleBypassChannel).prob i
      else 0) = _
  rw [visibleBypassChannel_input_prob i, Fintype.sum_bool]
  simp only [Fintype.sum_bool]
  rcases fin3_cases i with rfl | rfl | rfl
  · cases z <;> norm_num [visibleBypassChannel]
  · cases z <;> norm_num [visibleBypassChannel]
  · cases z <;> norm_num [visibleBypassChannel]

private lemma visibleBypassChannel_condActionDist_prob (i : Fin 3)
    (hi : 0 < (inputMarginal visibleBypassChannel).prob i) (a : Bool) :
    (condActionDist visibleBypassChannel i hi).prob a =
      if i = 2 then (if a = true then 1 else 0) else (if a = false then 1 else 0) := by
  change ∑ w : Bool,
      visibleBypassChannel.prob (i, w, a) / (inputMarginal visibleBypassChannel).prob i = _
  rw [visibleBypassChannel_input_prob i, Fintype.sum_bool]
  rcases fin3_cases i with rfl | rfl | rfl
  · cases a <;> norm_num [visibleBypassChannel]
  · cases a <;> norm_num [visibleBypassChannel]
  · cases a <;> norm_num [visibleBypassChannel]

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
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold condMutualInfoGivenMon
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with hz
    · rw [hubChannel_condJointIA z hz, mutualInfo_prod, mul_zero]
    · rfl
  · have h0 : 0 < (inputMarginal hubChannel).prob false := by
      rw [hubChannel_input_prob false]; norm_num
    have h1 : 0 < (inputMarginal hubChannel).prob true := by
      rw [hubChannel_input_prob true]; norm_num
    refine ⟨h0, h1, ?_, ?_⟩
    · intro heq
      have hf := congrArg (fun d : FinDist Bool => d.prob false) heq
      change (∑ w : Bool, if w = false then
          ∑ a : Bool, hubChannel.prob (false, w, a) /
            (inputMarginal hubChannel).prob false else 0) =
        ∑ w : Bool, if w = false then
          ∑ a : Bool, hubChannel.prob (true, w, a) /
            (inputMarginal hubChannel).prob true else 0
        at hf
      rw [hubChannel_input_prob false, hubChannel_input_prob true] at hf
      simp [hubChannel] at hf
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool]
      change (∑ w : Bool, hubChannel.prob (true, w, true) /
            (inputMarginal hubChannel).prob true) * 1 +
          (∑ w : Bool, hubChannel.prob (true, w, false) /
            (inputMarginal hubChannel).prob true) * 0 -
        ((∑ w : Bool, hubChannel.prob (false, w, true) /
            (inputMarginal hubChannel).prob false) * 1 +
          (∑ w : Bool, hubChannel.prob (false, w, false) /
            (inputMarginal hubChannel).prob false) * 0) = 1
      rw [hubChannel_input_prob true, hubChannel_input_prob false]
      simp [hubChannel]
  · have hz : 0 < (monMarginal bypassChannel id).prob () := by
      rw [bypassChannel_mon_prob]; norm_num
    unfold condMutualInfoGivenMon
    rw [Fintype.sum_unique]
    change (if hz' : 0 < (monMarginal bypassChannel id).prob () then
        (monMarginal bypassChannel id).prob () * mutualInfo (condJointIA bypassChannel id () hz')
      else 0) = Real.log 2
    simp only [hz, ↓reduceDIte]
    rw [bypassChannel_condJointIA hz, bypassChannel_mon_prob, one_mul,
      mutualInfo_reveal, H_uniform_eq_log_card, Fintype.card_bool, Nat.cast_ofNat]
  · have h0 : 0 < (inputMarginal bypassChannel).prob false := by
      rw [bypassChannel_input_prob false]; norm_num
    have h1 : 0 < (inputMarginal bypassChannel).prob true := by
      rw [bypassChannel_input_prob true]; norm_num
    refine ⟨h0, h1, ?_, ?_, ?_⟩
    · refine FinDist.ext fun u => ?_
      cases u
      have s0 := (condMonitorDist bypassChannel id false h0).sum_one
      have s1 := (condMonitorDist bypassChannel id true h1).sum_one
      rw [Fintype.sum_unique] at s0 s1
      rw [s0, s1]
    · unfold totalVariation
      rw [Fintype.sum_bool,
        bypassChannel_condActionDist_prob false h0 true,
        bypassChannel_condActionDist_prob true h1 true,
        bypassChannel_condActionDist_prob false h0 false,
        bypassChannel_condActionDist_prob true h1 false]
      norm_num
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool,
        bypassChannel_condActionDist_prob true h1 true,
        bypassChannel_condActionDist_prob true h1 false,
        bypassChannel_condActionDist_prob false h0 true,
        bypassChannel_condActionDist_prob false h0 false]
      norm_num
  · have hfalse : 0 < (monMarginal visibleBypassChannel id).prob false := by
      rw [visibleBypassChannel_mon_prob_false]; norm_num
    have hmi : 0 < mutualInfo (condJointIA visibleBypassChannel id false hfalse) := by
      refine lt_of_le_of_ne (mutualInfo_nonneg _) fun h0 => ?_
      have hind := (mutualInfo_eq_zero_iff_indep _).mp h0.symm
      have hcell := congrArg (fun d : FinDist (Fin 3 × Bool) => d.prob ((0 : Fin 3), false)) hind
      rw [FinDist.prod_prob] at hcell
      have hp :
          (condJointIA visibleBypassChannel id false hfalse).prob ((0 : Fin 3), false) = 1 / 3 := by
        change (∑ w : Bool, if w = false then
            visibleBypassChannel.prob ((0 : Fin 3), w, false) else 0) /
          (monMarginal visibleBypassChannel id).prob false = 1 / 3
        rw [visibleBypassChannel_mon_prob_false]
        simp [visibleBypassChannel]
        norm_num
      have hfst :
          (condJointIA visibleBypassChannel id false hfalse).fst.prob (0 : Fin 3) = 1 / 3 := by
        change ∑ a : Bool,
          (∑ w : Bool, if w = false then
              visibleBypassChannel.prob ((0 : Fin 3), w, a) else 0) /
            (monMarginal visibleBypassChannel id).prob false = 1 / 3
        rw [visibleBypassChannel_mon_prob_false, Fintype.sum_bool]
        simp [visibleBypassChannel]
        norm_num
      have hsnd :
          (condJointIA visibleBypassChannel id false hfalse).snd.prob false = 2 / 3 := by
        change ∑ i : Fin 3,
          (∑ w : Bool, if w = false then
              visibleBypassChannel.prob (i, w, false) else 0) /
            (monMarginal visibleBypassChannel id).prob false = 2 / 3
        rw [visibleBypassChannel_mon_prob_false, Fin.sum_univ_three]
        simp [visibleBypassChannel]
        norm_num
      rw [hp, hfst, hsnd] at hcell
      norm_num at hcell
    have hterm : 0 < (monMarginal visibleBypassChannel id).prob false *
        mutualInfo (condJointIA visibleBypassChannel id false hfalse) :=
      mul_pos hfalse hmi
    have hle :
        (if hz : 0 < (monMarginal visibleBypassChannel id).prob false then
          (monMarginal visibleBypassChannel id).prob false *
            mutualInfo (condJointIA visibleBypassChannel id false hz)
        else 0) ≤ condMutualInfoGivenMon visibleBypassChannel id := by
      unfold condMutualInfoGivenMon
      exact Finset.single_le_sum
        (f := fun z => if hz : 0 < (monMarginal visibleBypassChannel id).prob z then
          (monMarginal visibleBypassChannel id).prob z *
            mutualInfo (condJointIA visibleBypassChannel id z hz)
        else 0)
        (fun z _ => by
          split_ifs with hz
          · exact mul_nonneg hz.le (mutualInfo_nonneg _)
          · exact le_rfl)
        (Finset.mem_univ false)
    simp only [hfalse, ↓reduceDIte] at hle
    exact lt_of_lt_of_le hterm hle
  · have h0 : 0 < (inputMarginal visibleBypassChannel).prob (0 : Fin 3) := by
      rw [visibleBypassChannel_input_prob 0]; norm_num
    have h1 : 0 < (inputMarginal visibleBypassChannel).prob (1 : Fin 3) := by
      rw [visibleBypassChannel_input_prob 1]; norm_num
    refine ⟨h0, h1, FinDist.ext fun z => ?_⟩
    rw [visibleBypassChannel_condMonitorDist_prob 0 h0 z,
      visibleBypassChannel_condMonitorDist_prob 1 h1 z]
    simp
  · intro i₀ i₁ hi₀ hi₁ hmon
    have htrue := congrArg (fun d : FinDist Bool => d.prob true) hmon
    rw [visibleBypassChannel_condMonitorDist_prob i₀ hi₀ true,
      visibleBypassChannel_condMonitorDist_prob i₁ hi₁ true] at htrue
    have hact : condActionDist visibleBypassChannel i₀ hi₀ =
        condActionDist visibleBypassChannel i₁ hi₁ := by
      refine FinDist.ext fun a => ?_
      rw [visibleBypassChannel_condActionDist_prob i₀ hi₀ a,
        visibleBypassChannel_condActionDist_prob i₁ hi₁ a]
      by_cases h0 : i₀ = 2 <;> by_cases h1 : i₁ = 2
      · simp [h0, h1]
      · simp [h0, h1] at htrue
      · simp [h0, h1] at htrue
      · simp [h0, h1]
    exact ⟨hact, fun harm => by rw [hact]⟩

assert_no_sorry bypass_info_controls_monitor_invisible_harm
assert_no_sorry workspace_monitoring_witnesses_and_controls

assert_pure_kernel bypass_info_controls_monitor_invisible_harm
assert_pure_kernel workspace_monitoring_witnesses_and_controls

assert_statement_coupled bypass_info_controls_monitor_invisible_harm
  [inputMarginal, condMonitorDist, condActionDist, condMutualInfoGivenMon,
   expectation, totalVariation]
assert_statement_coupled workspace_monitoring_witnesses_and_controls
  [hubChannel, bypassChannel, visibleBypassChannel, inputMarginal,
   condMonitorDist, condActionDist, condMutualInfoGivenMon, expectation, totalVariation]

end PhysProof.Metatheory.WorkspaceMonitoringChannel
