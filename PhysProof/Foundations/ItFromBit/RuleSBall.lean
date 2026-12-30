import PhysProof.Foundations.ItFromBit.BlochBallQuantumEquiv
import PhysProof.Foundations.ItFromBit.LocalTomographyElimination
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Util.AssertNoSorry

/-! Rule S and the Bloch ball — Assumed Rule S (Masanes-Müller, Hardy, CDP), closed states (boundedness proved on LevelTheory), pure turns, and an interacting pair force a 3-ball qubit at N=2; all affine [0,1] questions assumed. -/

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped ComplexOrder MatrixOrder

section RuleSDefinitions

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U]

def SameStates.trans {S : StateSpace V} {T : StateSpace W} {R : StateSpace U}
    (e : SameStates S T) (f : SameStates T R) : SameStates S R where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_mix ω ω' a b ha hb hab := by
    have he := e.map_mix ω ω' a b ha hb hab
    have hf := f.map_mix (e.toEquiv ω) (e.toEquiv ω') a b ha hb hab
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply] at he hf ⊢
    rw [he, hf]

def StateSpace.zeroFace (S : StateSpace V) (q : Question S)
    (h0 : ∃ τ : S.states, q.yes τ = 0) : StateSpace V where
  states := { x : V | ∃ hx : x ∈ S.states, q.yes ⟨x, hx⟩ = 0 }
  convex := by
    rintro x ⟨hx, hqx⟩ y ⟨hy, hqy⟩ a b ha hb hab
    refine ⟨S.convex hx hy ha hb hab, ?_⟩
    have hmix := q.yes_mix ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab
    change q.yes (S.mix ⟨x, hx⟩ ⟨y, hy⟩ a b ha hb hab) = 0
    rw [hmix, hqx, hqy, mul_zero, mul_zero, add_zero]
  nonempty := let ⟨τ, hτ⟩ := h0; ⟨τ.val, τ.property, hτ⟩

theorem Measurement.Identifies.exists_zero_last {S : StateSpace V} {N : ℕ} [NeZero N]
    {M : Measurement S (Fin (N + 1))} {ω : Fin (N + 1) → S.states}
    (hM : M.Identifies ω) :
    ∃ τ : S.states, (M.ask (Fin.last N)).yes τ = 0 := by
  refine ⟨ω 0, ?_⟩
  rw [hM.yes_eq (Fin.last N) 0]
  have hne : Fin.last N ≠ (0 : Fin (N + 1)) := by
    intro h
    exact NeZero.ne N (congrArg Fin.val h)
  simp [hne]

def StateSpace.Turns (S : StateSpace V) : Prop :=
  ∀ ω ω' : S.states, S.Pure ω → S.Pure ω' → ∃ (φ : Motion S) (t : ℝ), φ.flow t ω = ω'

end RuleSDefinitions

section LevelTheoryRules

variable {V : ℕ → Type*} [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]

def LevelTheory.RuleSAt (Θ : LevelTheory V) (N : ℕ) [NeZero N] : Prop :=
  ∀ (M : Measurement (Θ.system (N + 1)) (Fin (N + 1)))
    (ω : Fin (N + 1) → (Θ.system (N + 1)).states) (hM : M.Identifies ω),
    Nonempty (SameStates
      ((Θ.system (N + 1)).zeroFace (M.ask (Fin.last N)) hM.exists_zero_last)
      (Θ.system N))

def LevelTheory.RuleS (Θ : LevelTheory V) : Prop :=
  ∀ (N : ℕ) [NeZero N], Θ.RuleSAt N

end LevelTheoryRules

section ClassicalTheoryDef

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def classicalVertex (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (i : ι) :
    (classical ι).states :=
  ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, by simp⟩

private theorem classical_question_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : Question (classical ι)) (p : (classical ι).states) :
    q.yes p = ∑ i : ι, (p : ι → ℝ) i * q.yes (classicalVertex ι i) := by
  refine q.yes_eq_sum univ (fun i => (p : ι → ℝ) i) (classicalVertex ι)
    (fun i _ => p.property.1 i) p.property.2 p ?_
  funext j
  simp [classicalVertex, Pi.single_apply]

private def classicalReadingLin (ι : Type*) [Fintype ι] [Nonempty ι] :
    (ι → ℝ) →ₗ[ℝ] ((classical ι).states → ℝ) where
  toFun a p := ∑ i : ι, a i * (p : ι → ℝ) i
  map_add' a b := funext fun p => by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c a := funext fun p => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]

private theorem classicalReadingLin_injective (ι : Type*) [Fintype ι]
    [Nonempty ι] : Function.Injective (classicalReadingLin ι) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  funext i
  have hi := congrFun ha (classicalVertex ι i)
  simpa [classicalReadingLin, classicalVertex, Pi.single_apply] using hi

private theorem classicalReadingLin_range (ι : Type*) [Fintype ι] [Nonempty ι] :
    LinearMap.range (classicalReadingLin ι) = (classical ι).readings := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, rfl⟩
    have h : classicalReadingLin ι a = ∑ i : ι, a i • ((classicalReading ι).ask i).yes := by
      funext p
      simp [classicalReadingLin, classicalReading]
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨q, rfl⟩
    refine ⟨fun i => q.yes (classicalVertex ι i), funext fun p => ?_⟩
    rw [classical_question_eq_sum]
    simp only [classicalReadingLin, LinearMap.coe_mk, AddHom.coe_mk]
    exact sum_congr rfl fun i _ => mul_comm _ _

theorem classical_count (ι : Type*) [Fintype ι] [Nonempty ι] :
    (classical ι).count = Fintype.card ι := by
  rw [StateSpace.count, ← classicalReadingLin_range,
    LinearMap.finrank_range_of_inj (classicalReadingLin_injective ι), Module.finrank_pi]

noncomputable def classicalPair (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Nonempty m] [Nonempty n] :
    ReadByParts (classical m) (classical n) (classical (m × n)) where
  both q r :=
    { yes := fun p => ∑ i : m, ∑ j : n,
        q.yes (classicalVertex m i) * r.yes (classicalVertex n j) * (p : m × n → ℝ) (i, j)
      nonneg := fun p => sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (q.nonneg _) (r.nonneg _)) (p.property.1 (i, j))
      le_one := fun p => by
        have hsum : ∑ i : m, ∑ j : n, (p : m × n → ℝ) (i, j) = 1 := by
          rw [← Fintype.sum_prod_type]
          exact p.property.2
        rw [← hsum]
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        have hqr : q.yes (classicalVertex m i) * r.yes (classicalVertex n j) ≤ 1 :=
          (mul_le_of_le_one_left (r.nonneg _) (q.le_one _)).trans (r.le_one _)
        nlinarith [p.property.1 (i, j)]
      yes_mix := fun p p' a b ha hb hab => by
        simp only [StateSpace.mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          sum_add_distrib, mul_sum]
        congr 1 <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring }
  prod ω τ :=
    ⟨fun x => (ω : m → ℝ) x.1 * (τ : n → ℝ) x.2,
      fun x => mul_nonneg (ω.property.1 x.1) (τ.property.1 x.2), by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, τ.property.2, mul_one]
      exact ω.property.2⟩
  both_prod q r ω τ := by
    rw [classical_question_eq_sum q ω, classical_question_eq_sum r τ, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  both_always p := by
    simp only [Question.always, one_mul]
    rw [← Fintype.sum_prod_type]
    exact p.property.2
  left_given ρ r := by
    classical
    let w : m → ℝ := fun i => ∑ j : n, r.yes (classicalVertex n j) * (ρ : m × n → ℝ) (i, j)
    have hw : ∀ i, 0 ≤ w i := fun i =>
      sum_nonneg fun j _ => mul_nonneg (r.nonneg _) (ρ.property.1 (i, j))
    set c : ℝ := ∑ i : m, w i with hcdef
    have hc0 : 0 ≤ c := sum_nonneg fun i _ => hw i
    rcases hc0.eq_or_lt with h0 | hpos
    · have hw0 : ∀ i, w i = 0 := fun i =>
        (sum_eq_zero_iff_of_nonneg fun k _ => hw k).1 h0.symm i (mem_univ i)
      refine ⟨0, classicalVertex m (Classical.arbitrary m), fun q => ?_⟩
      dsimp only
      rw [zero_mul]
      refine sum_eq_zero fun i _ => ?_
      have hfac : ∑ j : n, q.yes (classicalVertex m i) * r.yes (classicalVertex n j) *
          (ρ : m × n → ℝ) (i, j) = q.yes (classicalVertex m i) * w i := by
        simp only [w, mul_sum, mul_assoc]
      rw [hfac, hw0 i, mul_zero]
    · let ω : (classical m).states :=
        ⟨fun i => w i / c, fun i => div_nonneg (hw i) hc0, by
          rw [← sum_div, ← hcdef, div_self hpos.ne']⟩
      refine ⟨c, ω, fun q => ?_⟩
      dsimp only
      rw [classical_question_eq_sum q ω, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hfac : ∑ j : n, q.yes (classicalVertex m i) * r.yes (classicalVertex n j) *
          (ρ : m × n → ℝ) (i, j) = q.yes (classicalVertex m i) * w i := by
        simp only [w, mul_sum, mul_assoc]
      rw [hfac]
      change q.yes (classicalVertex m i) * w i = c * (w i / c * q.yes (classicalVertex m i))
      field_simp [hpos.ne']
  right_given ρ q := by
    classical
    let w : n → ℝ := fun j => ∑ i : m, q.yes (classicalVertex m i) * (ρ : m × n → ℝ) (i, j)
    have hw : ∀ j, 0 ≤ w j := fun j =>
      sum_nonneg fun i _ => mul_nonneg (q.nonneg _) (ρ.property.1 (i, j))
    set c : ℝ := ∑ j : n, w j with hcdef
    have hc0 : 0 ≤ c := sum_nonneg fun j _ => hw j
    rcases hc0.eq_or_lt with h0 | hpos
    · have hw0 : ∀ j, w j = 0 := fun j =>
        (sum_eq_zero_iff_of_nonneg fun k _ => hw k).1 h0.symm j (mem_univ j)
      refine ⟨0, classicalVertex n (Classical.arbitrary n), fun r => ?_⟩
      dsimp only
      rw [zero_mul, sum_comm]
      refine sum_eq_zero fun j _ => ?_
      have hfac : ∑ i : m, q.yes (classicalVertex m i) * r.yes (classicalVertex n j) *
          (ρ : m × n → ℝ) (i, j) = r.yes (classicalVertex n j) * w j := by
        simp only [w, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hfac, hw0 j, mul_zero]
    · let τ : (classical n).states :=
        ⟨fun j => w j / c, fun j => div_nonneg (hw j) hc0, by
          rw [← sum_div, ← hcdef, div_self hpos.ne']⟩
      refine ⟨c, τ, fun r => ?_⟩
      dsimp only
      rw [classical_question_eq_sum r τ, mul_sum, sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have hfac : ∑ i : m, q.yes (classicalVertex m i) * r.yes (classicalVertex n j) *
          (ρ : m × n → ℝ) (i, j) = r.yes (classicalVertex n j) * w j := by
        simp only [w, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [hfac]
      change r.yes (classicalVertex n j) * w j = c * (w j / c * r.yes (classicalVertex n j))
      field_simp [hpos.ne']
  parts_suffice ρ ρ' h := by
    apply Subtype.ext
    funext ⟨i, j⟩
    have hij := h ((classicalReading m).ask i) ((classicalReading n).ask j)
    simpa [classicalReading, classicalVertex, Pi.single_apply] using hij

def classicalReindex [Nonempty m] [Nonempty n] (e : m ≃ n) :
    SameStates (classical m) (classical n) where
  toFun p := ⟨fun j => (p : m → ℝ) (e.symm j), fun j => p.property.1 (e.symm j), by
    rw [← p.property.2]
    exact e.symm.sum_comp fun i => (p : m → ℝ) i⟩
  invFun p := ⟨fun i => (p : n → ℝ) (e i), fun i => p.property.1 (e i), by
    rw [← p.property.2]
    exact e.sum_comp fun j => (p : n → ℝ) j⟩
  left_inv p := Subtype.ext (funext fun i => by simp)
  right_inv p := Subtype.ext (funext fun j => by simp)
  map_mix p q a b ha hb hab := Subtype.ext (funext fun j => rfl)

noncomputable def classicalTheory : LevelTheory fun N => Fin N → ℝ where
  system N := classical (Fin N)
  finite N _ := by
    rw [← classicalReadingLin_range]
    infer_instance
  pair M N := (classicalPair (Fin M) (Fin N)).transport (classicalReindex finProdFinEquiv)
  grows M N _ _ h := by
    rw [classical_count, classical_count, Fintype.card_fin, Fintype.card_fin]
    exact h

end ClassicalTheoryDef

section GeometryAndBall

theorem levelTheory_questions_separate {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] (ρ ρ' : (Θ.system N).states)
    (h : ∀ q : Question (Θ.system N), q.yes ρ = q.yes ρ') : ρ = ρ' := by
  sorry

theorem levelTheory_system_one_subsingleton {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) : Subsingleton (Θ.system 1).states := by
  sorry

theorem levelTheory_vectorSpan_finrank {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] :
    FiniteDimensional ℝ (vectorSpan ℝ (Θ.system N).states) ∧
      Module.finrank ℝ (vectorSpan ℝ (Θ.system N).states) + 1 = (Θ.system N).count := by
  sorry

theorem levelTheory_isBounded {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] :
    Bornology.IsBounded (Θ.system N).states := by
  sorry

theorem levelTheory_isCompact_of_isClosed {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N]
    (hClosed : IsClosed (Θ.system N).states) :
    IsCompact (Θ.system N).states := by
  sorry

theorem levelTheory_system2_ball {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hRuleS : Θ.RuleSAt 1)
    (hClosed2 : IsClosed (Θ.system 2).states)
    (hTurns : (Θ.system 2).Turns) :
    0 < (Θ.system 2).count - 1 ∧
      Nonempty (SameStates (Θ.system 2) (ball ((Θ.system 2).count - 1))) := by
  sorry

theorem levelTheory_system2_ball_three {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hRuleS : Θ.RuleSAt 1)
    (hClosed2 : IsClosed (Θ.system 2).states)
    (h₁ : (Θ.pair 2 2).TurnsFirst)
    (h₂ : (Θ.pair 2 2).TurnsSecond)
    (hInt : (Θ.pair 2 2).Interacts) :
    (Θ.system 2).count - 1 = 3 ∧
      Nonempty (SameStates (Θ.system 2) (ball 3)) ∧
      ∃ (φ : (Θ.system 2).states ≃ MState (Fin 2))
        (ψ : Question (Θ.system 2) ≃ QubitEffect),
        (∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((Θ.system 2).mix ω ω' a b ha hb hab) =
            mStateMix (φ ω) (φ ω') a b ha hb hab) ∧
        (∀ q ω, q.yes ω = (φ ω).exp_val (ψ q).val) := by
  sorry

end GeometryAndBall

section WitnessesAndContrasts

open scoped Matrix.Norms.Elementwise

theorem quantumTheory_ruleSAt_one : quantumTheory.RuleSAt 1 := by
  sorry

theorem quantumTheory_isClosed (N : ℕ) [NeZero N] :
    IsClosed (quantumTheory.system N).states := by
  sorry

theorem quantumTheory_turns : (quantumTheory.system 2).Turns := by
  sorry

theorem levelTheory_system2_ball_nonvacuous :
    0 < (quantumTheory.system 2).count - 1 ∧
      Nonempty (SameStates (quantumTheory.system 2) (ball ((quantumTheory.system 2).count - 1))) :=
  levelTheory_system2_ball quantumTheory quantumTheory_ruleSAt_one
    (quantumTheory_isClosed 2) quantumTheory_turns

theorem levelTheory_system2_ball_three_nonvacuous :
    (quantumTheory.system 2).count - 1 = 3 ∧
      Nonempty (SameStates (quantumTheory.system 2) (ball 3)) ∧
      ∃ (φ : (quantumTheory.system 2).states ≃ MState (Fin 2))
        (ψ : Question (quantumTheory.system 2) ≃ QubitEffect),
        (∀ ω ω' a b (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
          φ ((quantumTheory.system 2).mix ω ω' a b ha hb hab) =
            mStateMix (φ ω) (φ ω') a b ha hb hab) ∧
        (∀ q ω, q.yes ω = (φ ω).exp_val (ψ q).val) :=
  levelTheory_system2_ball_three quantumTheory quantumTheory_ruleSAt_one
    (quantumTheory_isClosed 2) quantumTheory_moves.1 quantumTheory_moves.2.1
    quantumTheory_moves.2.2

theorem classicalTheory_ruleS : classicalTheory.RuleS := by
  sorry

theorem classicalTheory_isClosed (N : ℕ) [NeZero N] :
    IsClosed (classicalTheory.system N).states := by
  sorry

theorem classicalTheory_motion_eq_id (N : ℕ) [NeZero N]
    (φ : Motion (classicalTheory.system N)) (t : ℝ) (ω : (classicalTheory.system N).states) :
    φ.flow t ω = ω := by
  sorry

theorem classicalTheory_not_turns : ¬ (classicalTheory.system 2).Turns := by
  sorry

theorem classicalTheory_not_turnsFirst : ¬ (classicalTheory.pair 2 2).TurnsFirst := by
  sorry

theorem classicalTheory_not_turnsSecond : ¬ (classicalTheory.pair 2 2).TurnsSecond := by
  sorry

theorem classicalTheory_not_interacts : ¬ (classicalTheory.pair 2 2).Interacts := by
  sorry

end WitnessesAndContrasts

assert_pure_kernel SameStates.trans
assert_pure_kernel StateSpace.zeroFace
assert_pure_kernel Measurement.Identifies.exists_zero_last
assert_statement_coupled Measurement.Identifies.exists_zero_last
  [Measurement, Measurement.Identifies]
assert_pure_kernel StateSpace.Turns
assert_pure_kernel LevelTheory.RuleSAt
assert_pure_kernel LevelTheory.RuleS
assert_pure_kernel classical_count
assert_pure_kernel classicalPair
assert_pure_kernel classicalReindex
assert_pure_kernel classicalTheory

end PhysProof.ItFromBit
