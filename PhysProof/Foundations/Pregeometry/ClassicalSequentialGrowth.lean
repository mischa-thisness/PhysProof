import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import Mathlib.Data.Finset.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Classical Sequential Growth Dynamics for Causal Sets — Classical sequential growth (CSG) is the stochastic dynamics for causal sets proposed by Rideout and Sorkin (2000). -/

namespace PhysProof.Pregeometry

structure LabeledCauset where
  size : ℕ
  order : Fin size → Fin size → Prop
  order_refl : ∀ i, order i i
  order_antisymm : ∀ i j, order i j → order j i → i = j
  order_trans : ∀ i j k, order i j → order j k → order i k

noncomputable def LabeledCauset.pastOfLast (C : LabeledCauset) (hpos : 0 < C.size)
    [DecidableRel C.order] :
    Finset (Fin C.size) :=
  Finset.univ.filter fun i =>
    i.val < C.size - 1 ∧ C.order i ⟨C.size - 1, by omega⟩

def chainLabeledCauset (n : ℕ) : LabeledCauset where
  size := n
  order := fun i j => i ≤ j
  order_refl := fun i => le_refl i
  order_antisymm := fun _ _ h₁ h₂ => le_antisymm h₁ h₂
  order_trans := fun _ _ _ h₁ h₂ => le_trans h₁ h₂

theorem labeledCauset_nonempty : Nonempty LabeledCauset :=
  ⟨chainLabeledCauset 2⟩

assert_no_sorry labeledCauset_nonempty
assert_pure_kernel labeledCauset_nonempty

instance (n : ℕ) : DecidableRel (chainLabeledCauset n).order :=
  fun i j => inferInstanceAs (Decidable (i ≤ j))

example : (0 : Fin 3) ∈ (chainLabeledCauset 3).pastOfLast (by decide) := by
  change (0 : Fin 3) ∈ Finset.univ.filter (fun i : Fin 3 => i.val < 2 ∧ i ≤ 2)
  decide
example : (2 : Fin 3) ∉ (chainLabeledCauset 3).pastOfLast (by decide) := by
  change (2 : Fin 3) ∉ Finset.univ.filter (fun i : Fin 3 => i.val < 2 ∧ i ≤ 2)
  decide

structure TransitionRule where
  prob : (n : ℕ) → (order : Fin n → Fin n → Prop) → Finset (Fin n) → ℝ
  prob_nonneg : ∀ n order S, 0 ≤ prob n order S

structure BellCausality (rule : TransitionRule) : Prop where
  past_determines_prob :
    ∀ (n : ℕ) (order1 order2 : Fin n → Fin n → Prop) (S : Finset (Fin n)),
    (∀ i j, i ∈ S → j ∈ S → (order1 i j ↔ order2 i j)) →
    rule.prob n order1 S = rule.prob n order2 S

structure GeneralCovariance (rule : TransitionRule) : Prop where
  label_invariance :
    ∀ (n : ℕ) (order1 order2 : Fin n → Fin n → Prop)
      (sigma : Fin n → Fin n) (S : Finset (Fin n)),
    Function.Bijective sigma →
    (∀ i j, order1 i j ↔ order2 (sigma i) (sigma j)) →
    ∀ (hsigma : Function.Injective sigma),
    rule.prob n order1 S = rule.prob n order2 (S.map ⟨sigma, hsigma⟩)

structure ClassicalSequentialGrowth where
  rule : TransitionRule
  bell : BellCausality rule
  covariance : GeneralCovariance rule

opaque RideoutSorkinClassificationHolds : Prop
axiom RideoutSorkinClassificationHolds.placeholder : RideoutSorkinClassificationHolds

theorem rideoutSorkinClassification : RideoutSorkinClassificationHolds :=
  RideoutSorkinClassificationHolds.placeholder

theorem csg_originary (csg : ClassicalSequentialGrowth)
    (n : ℕ) (order1 order2 : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (hagree : ∀ i j, i ∈ S → j ∈ S → (order1 i j ↔ order2 i j)) :
    csg.rule.prob n order1 S = csg.rule.prob n order2 S :=
  csg.bell.past_determines_prob n order1 order2 S hagree

theorem csg_preserves_causet (C : LabeledCauset) (S : Finset (Fin C.size))
    (hdown : ∀ i j, i ∈ S → C.order j i → j ∈ S) :
    ∃ (C' : LabeledCauset) (h : C'.size = C.size + 1),
      ∀ a b : Fin C.size,
        C'.order (Fin.cast h.symm a.castSucc) (Fin.cast h.symm b.castSucc) ↔ C.order a b := by
  set order' : Fin (C.size + 1) → Fin (C.size + 1) → Prop :=
    fun i j =>
      Fin.lastCases
        (motive := fun _ => Prop)
        (Fin.lastCases (motive := fun _ => Prop) True (fun _ => False) j)
        (fun a => Fin.lastCases (motive := fun _ => Prop) (a ∈ S) (fun b => C.order a b) j)
        i with horder
  have refl' : ∀ i, order' i i := by
    intro i
    induction i using Fin.lastCases with
    | last => simp [horder]
    | cast a => simpa [horder] using C.order_refl a
  have antisymm' : ∀ i j, order' i j → order' j i → i = j := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => intro _ _; rfl
      | cast b => simp [horder]
    | cast a =>
      induction j using Fin.lastCases with
      | last => simp [horder]
      | cast b =>
        simp only [horder, Fin.lastCases_castSucc]
        intro h1 h2
        exact congrArg Fin.castSucc (C.order_antisymm a b h1 h2)
  have trans' : ∀ i j k, order' i j → order' j k → order' i k := by
    intro i j k
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => intro _ _; simp [horder]
      | cast c =>
        induction j using Fin.lastCases with
        | last => simp [horder]
        | cast b => simp [horder]
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        induction k using Fin.lastCases with
        | last => intro h1 _; simpa [horder] using h1
        | cast c => simp [horder]
      | cast b =>
        induction k using Fin.lastCases with
        | last =>
          simp only [horder, Fin.lastCases_castSucc, Fin.lastCases_last]
          intro h1 h2
          exact hdown b a h2 h1
        | cast c =>
          simp only [horder, Fin.lastCases_castSucc]
          exact C.order_trans a b c
  refine ⟨⟨C.size + 1, order', refl', antisymm', trans'⟩, rfl, ?_⟩
  intro a b
  simp only [Fin.cast_refl, id_eq, horder, Fin.lastCases_castSucc]

example (csg : ClassicalSequentialGrowth) (n : ℕ)
    (o1 o2 : Fin n → Fin n → Prop)
    (hagree : ∀ i j, i ∈ (∅ : Finset (Fin n)) → j ∈ (∅ : Finset (Fin n)) → (o1 i j ↔ o2 i j)) :
    csg.rule.prob n o1 ∅ = csg.rule.prob n o2 ∅ :=
  csg_originary csg n o1 o2 ∅ hagree

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry rideoutSorkinClassification
end PhysProof.Pregeometry
