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
open scoped ComplexOrder MatrixOrder Pointwise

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
  have aux : ∀ (M : ℕ) [NeZero M], N * 1 = M → ∀ (a b : (Θ.system M).states),
      (∀ q : Question (Θ.system M), q.yes a = q.yes b) → a = b := by
    intro M _ hM
    subst hM
    intro a b hab
    exact (Θ.pair N 1).parts_suffice a b fun q r => hab ((Θ.pair N 1).both q r)
  exact aux N (Nat.mul_one N) ρ ρ' h

theorem levelTheory_system_one_subsingleton {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) : Subsingleton (Θ.system 1).states := by
  have := Θ.finite 1
  obtain ⟨r, -, hpow⟩ := Θ.exists_count_eq_pow
  have hcnt : Module.finrank ℝ (Θ.system 1).readings = 1 := by
    simpa [StateSpace.count] using hpow 1
  have h1mem : (Question.always (Θ.system 1)).yes ∈ (Θ.system 1).readings :=
    Submodule.subset_span ⟨Question.always (Θ.system 1), rfl⟩
  have h1ne : (⟨(Question.always (Θ.system 1)).yes, h1mem⟩ : (Θ.system 1).readings) ≠ 0 := by
    intro h0
    obtain ⟨o, ho⟩ := (Θ.system 1).nonempty
    have hval := congrFun (congrArg Subtype.val h0) ⟨o, ho⟩
    simp [Question.always] at hval
  have hspan : Submodule.span ℝ
      ({⟨(Question.always (Θ.system 1)).yes, h1mem⟩} : Set (Θ.system 1).readings) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton h1ne, hcnt]
  refine ⟨fun ρ ρ' => levelTheory_questions_separate Θ 1 ρ ρ' fun q => ?_⟩
  have hqmem : (⟨q.yes, Submodule.subset_span ⟨q, rfl⟩⟩ : (Θ.system 1).readings) ∈
      Submodule.span ℝ ({⟨(Question.always (Θ.system 1)).yes, h1mem⟩} :
        Set (Θ.system 1).readings) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hqmem
  obtain ⟨c, hc⟩ := hqmem
  have hqeq : q.yes = fun _ => c := funext fun ω => by
    have := congrFun (congrArg Subtype.val hc) ω
    simpa [Question.always] using this.symm
  rw [hqeq]

private theorem affine_sub_eq_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ᵃ[ℝ] ℝ) (x y : V) : A x - A y = A.linear (x - y) := by
  have h := A.map_vadd y (x - y)
  simp only [vadd_eq_add, sub_add_cancel] at h
  linarith

private theorem levelTheory_affine_eval_injective {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] :
    ∃ (q : Fin (Θ.system N).count → Question (Θ.system N))
      (A : Fin (Θ.system N).count → (V N →ᵃ[ℝ] ℝ)),
      (Submodule.span ℝ (Set.range fun i => (q i).yes) = (Θ.system N).readings) ∧
      (∀ i (ω : (Θ.system N).states), (q i).yes ω = A i ω) ∧
      Function.Injective (fun u : vectorSpan ℝ (Θ.system N).states =>
        fun i => (A i).linear (u : V N)) := by
  classical
  have := Θ.finite N
  obtain ⟨q, -, hqspan⟩ := (Θ.system N).exists_basis
  choose A hA using fun i => (q i).exists_affineMap
  refine ⟨q, A, hqspan, hA, ?_⟩
  let L : vectorSpan ℝ (Θ.system N).states →ₗ[ℝ] (Fin (Θ.system N).count → ℝ) :=
    { toFun := fun u i => (A i).linear (u : V N)
      map_add' := fun u v => funext fun i => by simp
      map_smul' := fun c u => funext fun i => by simp }
  change Function.Injective L
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have hu_mem : (u : V N) ∈ Submodule.span ℝ ((Θ.system N).states -ᵥ (Θ.system N).states) := by
    simpa only [vectorSpan_def] using u.property
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 hu_mem
  have hdiff : ∀ d : ((Θ.system N).states -ᵥ (Θ.system N).states : Set (V N)),
      ∃ x y : (Θ.system N).states, (x : V N) - (y : V N) = (d : V N) := by
    intro d
    rcases d.property with ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩
  choose x y hxy using hdiff
  let p : c.support → ℝ := fun d => max (c d) 0
  let m : c.support → ℝ := fun d => max (-c d) 0
  have hp_nn : ∀ d, 0 ≤ p d := fun d => le_max_right _ _
  have hm_nn : ∀ d, 0 ≤ m d := fun d => le_max_right _ _
  have hpm : ∀ d : c.support, p d - m d = c d := fun d => by
    dsimp only [p, m]
    rcases le_total 0 (c d) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  set M : ℝ := ∑ d : c.support, (p d + m d) with hMdef
  have hM_nn : 0 ≤ M := sum_nonneg fun d _ => add_nonneg (hp_nn d) (hm_nn d)
  have hu_eq : (u : V N) = ∑ d : c.support, c d • ((x d : V N) - (y d : V N)) := by
    rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
    exact sum_congr rfl fun d _ => by rw [hxy d]
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hzero : ∀ d : c.support, p d + m d = 0 := fun d =>
      (sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (hp_nn k) (hm_nn k)).1 hM0.symm d
        (mem_univ d)
    apply Subtype.ext
    rw [hu_eq]
    refine sum_eq_zero fun d _ => ?_
    have hcd : c d = 0 := by linarith [hp_nn d, hm_nn d, hpm d, hzero d]
    rw [hcd, zero_smul]
  · let w : Bool × c.support → ℝ := fun e => (if e.1 then p e.2 else m e.2) / M
    let z₁ : Bool × c.support → (Θ.system N).states := fun e => if e.1 then x e.2 else y e.2
    let z₂ : Bool × c.support → (Θ.system N).states := fun e => if e.1 then y e.2 else x e.2
    have hw_nn : ∀ e : Bool × c.support, 0 ≤ w e := fun e => by
      dsimp only [w]
      split_ifs
      · exact div_nonneg (hp_nn e.2) hM_nn
      · exact div_nonneg (hm_nn e.2) hM_nn
    have hw_sum : ∑ e : Bool × c.support, w e = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [w, ite_true, Bool.false_eq_true, ite_false, ← sum_add_distrib, ← add_div,
        ← sum_div, ← hMdef, div_self hMpos.ne']
    let ρ : (Θ.system N).states :=
      ⟨∑ e : Bool × c.support, w e • (z₁ e : V N),
        (Θ.system N).convex.sum_mem (fun e _ => hw_nn e) hw_sum fun e _ => (z₁ e).property⟩
    let ρ' : (Θ.system N).states :=
      ⟨∑ e : Bool × c.support, w e • (z₂ e : V N),
        (Θ.system N).convex.sum_mem (fun e _ => hw_nn e) hw_sum fun e _ => (z₂ e).property⟩
    have hρ_sub : (ρ : V N) - (ρ' : V N) = M⁻¹ • (u : V N) := by
      change (∑ e : Bool × c.support, w e • (z₁ e : V N)) -
          (∑ e : Bool × c.support, w e • (z₂ e : V N)) = M⁻¹ • (u : V N)
      rw [hu_eq, smul_sum, ← sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_bool,
        ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [w, z₁, z₂, ite_true, Bool.false_eq_true, ite_false, div_eq_inv_mul, ← hpm d]
      module
    have hq_eq : ∀ i : Fin (Θ.system N).count, (q i).yes ρ = (q i).yes ρ' := by
      intro i
      have hdiffA : (q i).yes ρ - (q i).yes ρ' = (A i).linear ((ρ : V N) - (ρ' : V N)) := by
        rw [hA i ρ, hA i ρ', affine_sub_eq_linear]
      have h0 : (A i).linear (u : V N) = 0 := congrFun hu i
      rw [hρ_sub, map_smul, h0, smul_zero] at hdiffA
      linarith
    have hall_span : ∀ f ∈ Submodule.span ℝ (Set.range fun i => (q i).yes), f ρ = f ρ' := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        exact hq_eq i
      | zero => rfl
      | add g₁ g₂ _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂]
      | smul a g _ hg => simp only [Pi.smul_apply, hg]
    have hall : ∀ r : Question (Θ.system N), r.yes ρ = r.yes ρ' := fun r =>
      hall_span r.yes (hqspan ▸ Submodule.subset_span ⟨r, rfl⟩)
    have hρeq : ρ = ρ' := levelTheory_questions_separate Θ N ρ ρ' hall
    have hzero : M⁻¹ • (u : V N) = 0 := by
      rw [← hρ_sub, hρeq, sub_self]
    exact Subtype.ext ((smul_eq_zero.1 hzero).resolve_left (inv_ne_zero hMpos.ne'))

theorem levelTheory_vectorSpan_finrank {V : ℕ → Type*}
    [∀ N, AddCommGroup (V N)] [∀ N, Module ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] :
    FiniteDimensional ℝ (vectorSpan ℝ (Θ.system N).states) ∧
      Module.finrank ℝ (vectorSpan ℝ (Θ.system N).states) + 1 = (Θ.system N).count := by
  have := Θ.finite N
  obtain ⟨q, A, hqspan, hA, hinj⟩ := levelTheory_affine_eval_injective Θ N
  let W := vectorSpan ℝ (Θ.system N).states
  let L : W →ₗ[ℝ] (Fin (Θ.system N).count → ℝ) :=
    { toFun := fun u i => (A i).linear (u : V N)
      map_add' := fun u v => funext fun i => by simp
      map_smul' := fun c u => funext fun i => by simp }
  have hL : Function.Injective L := hinj
  have hfd : FiniteDimensional ℝ W := FiniteDimensional.of_injective L hL
  refine ⟨hfd, ?_⟩
  obtain ⟨o, ho⟩ := (Θ.system N).nonempty
  let Ψ : (ℝ × Module.Dual ℝ W) →ₗ[ℝ] ((Θ.system N).states → ℝ) :=
    { toFun := fun p ω => p.1 + p.2 ⟨(ω : V N) - o, vsub_mem_vectorSpan ℝ ω.property ho⟩
      map_add' := fun p₁ p₂ => funext fun ω => by simp; ring
      map_smul' := fun c p => funext fun ω => by simp; ring }
  have hle_range : (Θ.system N).readings ≤ LinearMap.range Ψ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨B, hB⟩ := r.exists_affineMap
    refine ⟨(B o, B.linear.comp W.subtype), funext fun ω => ?_⟩
    change B o + B.linear ((ω : V N) - o) = r.yes ω
    rw [hB ω]
    have hv := affine_sub_eq_linear B (ω : V N) o
    linarith
  have hupper : (Θ.system N).count ≤ Module.finrank ℝ W + 1 := by
    have h1 : Module.finrank ℝ (Θ.system N).readings ≤ Module.finrank ℝ (LinearMap.range Ψ) :=
      Submodule.finrank_mono hle_range
    have h2 : Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ (ℝ × Module.Dual ℝ W) :=
      LinearMap.finrank_range_le Ψ
    rw [Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq] at h2
    change Module.finrank ℝ (Θ.system N).readings ≤ Module.finrank ℝ W + 1
    omega
  have h1mem : (Question.always (Θ.system N)).yes ∈
      Submodule.span ℝ (Set.range fun i => (q i).yes) := by
    rw [hqspan]
    exact Submodule.subset_span ⟨Question.always (Θ.system N), rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1mem
  let φc : (Fin (Θ.system N).count → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i : Fin (Θ.system N).count, c i * v i
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring }
  have hφc_ne : φc ≠ 0 := by
    intro h0
    have h1 := congrFun hc ⟨o, ho⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Question.always] at h1
    have h2 := LinearMap.congr_fun h0 (fun i => (q i).yes ⟨o, ho⟩)
    simp only [φc, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h2
    linarith
  have hL_ker : LinearMap.range L ≤ LinearMap.ker φc := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    let ψ : V N →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i : Fin (Θ.system N).count, c i * (A i).linear v
        map_add' := fun v₁ v₂ => by simp only [map_add, mul_add, sum_add_distrib]
        map_smul' := fun a v => by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring }
    have hψ : ∀ v ∈ Submodule.span ℝ ((Θ.system N).states -ᵥ (Θ.system N).states), ψ v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem d hd =>
        rcases hd with ⟨x, hx, y, hy, rfl⟩
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        have hterm : ∀ i : Fin (Θ.system N).count,
            (A i).linear (x -ᵥ y) = (q i).yes ⟨x, hx⟩ - (q i).yes ⟨y, hy⟩ := fun i => by
          rw [hA i ⟨x, hx⟩, hA i ⟨y, hy⟩, vsub_eq_sub, affine_sub_eq_linear]
        simp_rw [hterm, mul_sub, sum_sub_distrib]
        have hx1 : ∑ i, c i * (q i).yes ⟨x, hx⟩ = 1 := by
          simpa [Question.always] using congrFun hc ⟨x, hx⟩
        have hy1 : ∑ i, c i * (q i).yes ⟨y, hy⟩ = 1 := by
          simpa [Question.always] using congrFun hc ⟨y, hy⟩
        linarith
      | zero => exact map_zero ψ
      | add v₁ v₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul a v _ hv => rw [map_smul, hv, smul_zero]
    have hu_mem : (u : V N) ∈ Submodule.span ℝ ((Θ.system N).states -ᵥ (Θ.system N).states) := by
      have huW : (u : V N) ∈ vectorSpan ℝ (Θ.system N).states := u.property
      rwa [vectorSpan_def] at huW
    exact hψ (u : V N) hu_mem
  have hker_ne : LinearMap.ker φc ≠ ⊤ := by
    intro htop
    apply hφc_ne
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker φc := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hv
  have hlower : Module.finrank ℝ W < (Θ.system N).count := by
    calc Module.finrank ℝ W
        = Module.finrank ℝ (LinearMap.range L) := (LinearMap.finrank_range_of_inj hL).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker φc) := Submodule.finrank_mono hL_ker
      _ < Module.finrank ℝ (Fin (Θ.system N).count → ℝ) := Submodule.finrank_lt hker_ne
      _ = (Θ.system N).count := by rw [Module.finrank_pi, Fintype.card_fin]
  change Module.finrank ℝ W + 1 = (Θ.system N).count
  omega

theorem levelTheory_isBounded {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N] :
    Bornology.IsBounded (Θ.system N).states := by
  have := Θ.finite N
  obtain ⟨q, A, -, hA, hinj⟩ := levelTheory_affine_eval_injective Θ N
  let W := vectorSpan ℝ (Θ.system N).states
  let L : W →ₗ[ℝ] (Fin (Θ.system N).count → ℝ) :=
    { toFun := fun u i => (A i).linear (u : V N)
      map_add' := fun u v => funext fun i => by simp
      map_smul' := fun c u => funext fun i => by simp }
  have hL : Function.Injective L := hinj
  have : FiniteDimensional ℝ W := (levelTheory_vectorSpan_finrank Θ N).1
  let e : W ≃L[ℝ] LinearMap.range L := (LinearEquiv.ofInjective L hL).toContinuousLinearEquiv
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖
  obtain ⟨o, ho⟩ := (Θ.system N).nonempty
  refine (Metric.isBounded_closedBall (x := o) (r := C)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  let u : W := ⟨x - o, vsub_mem_vectorSpan ℝ hx ho⟩
  have hLu : ‖L u‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    change |(A i).linear (x - o)| ≤ 1
    have hdiff : (A i).linear (x - o) = (q i).yes ⟨x, hx⟩ - (q i).yes ⟨o, ho⟩ := by
      rw [hA i ⟨x, hx⟩, hA i ⟨o, ho⟩, affine_sub_eq_linear]
    rw [hdiff, abs_le]
    constructor <;> linarith [(q i).nonneg ⟨x, hx⟩, (q i).le_one ⟨x, hx⟩,
      (q i).nonneg ⟨o, ho⟩, (q i).le_one ⟨o, ho⟩]
  have hnorm : ‖x - o‖ ≤ C * ‖L u‖ := by
    have h0 : ‖x - o‖ = ‖u‖ := rfl
    have h1 : ‖u‖ = ‖e.symm.toContinuousLinearMap (e u)‖ := by simp
    have h2 : ‖e.symm.toContinuousLinearMap (e u)‖ ≤ C * ‖e u‖ :=
      ContinuousLinearMap.le_opNorm e.symm.toContinuousLinearMap (e u)
    have h3 : ‖e u‖ = ‖L u‖ := rfl
    rw [h0, h1, ← h3]
    exact h2
  have hC : 0 ≤ C := norm_nonneg _
  nlinarith

theorem levelTheory_isCompact_of_isClosed {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V) (N : ℕ) [NeZero N]
    (hClosed : IsClosed (Θ.system N).states) :
    IsCompact (Θ.system N).states := by
  let W := vectorSpan ℝ (Θ.system N).states
  have : FiniteDimensional ℝ W := (levelTheory_vectorSpan_finrank Θ N).1
  obtain ⟨o, ho⟩ := (Θ.system N).nonempty
  let ι : W → V N := fun w => o + (w : V N)
  have hι_cont : Continuous ι := continuous_const.add continuous_subtypeVal
  let K₀ : Set W := ι ⁻¹' (Θ.system N).states
  have hK₀_closed : IsClosed K₀ := hClosed.preimage hι_cont
  have hK₀_bdd : Bornology.IsBounded K₀ := by
    obtain ⟨R, hR⟩ := (levelTheory_isBounded Θ N).subset_closedBall o
    refine (Metric.isBounded_closedBall (x := (0 : W)) (r := R)).subset ?_
    intro w hw
    have hw' : o + (w : V N) ∈ Metric.closedBall o R := hR hw
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw'
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
  have hK₀_comp : IsCompact K₀ := Metric.isCompact_of_isClosed_isBounded hK₀_closed hK₀_bdd
  have himg : ι '' K₀ = (Θ.system N).states := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      refine ⟨⟨x - o, vsub_mem_vectorSpan ℝ hx ho⟩, ?_, by simp [ι]⟩
      change o + (x - o) ∈ (Θ.system N).states
      simpa using hx
  rw [← himg]
  exact hK₀_comp.image hι_cont

private def bodySpace {k : ℕ} (K : Set (E k)) (hconv : Convex ℝ K) (hne : K.Nonempty) :
    StateSpace (E k) where
  states := K
  convex := hconv
  nonempty := hne

private theorem body_nonempty_interior {k : ℕ} {K : Set (E k)} (hconv : Convex ℝ K)
    (h0 : (0 : E k) ∈ K) (hspan : Submodule.span ℝ K = ⊤) : (interior K).Nonempty := by
  classical
  obtain ⟨s, hsK, hs_span, hli⟩ := exists_linearIndependent ℝ K
  have hs_top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → E k)) := by
    rw [Subtype.range_coe, hs_span, hspan]
  let b : Module.Basis s ℝ (E k) := Module.Basis.mk hli hs_top
  have hfin : s.Finite := Set.finite_coe_iff.1 hli.finite
  have : Fintype s := hfin.fintype
  let f : E k →L[ℝ] (s → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  let U : Set (E k) := {y | (∀ i : s, 0 < f y i) ∧ ∑ i : s, f y i < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {y : E k | ∀ i : s, 0 < f y i} := by
      have heq : {y : E k | ∀ i : s, 0 < f y i} = ⋂ i : s, {y : E k | 0 < f y i} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).comp f.continuous)
    have h2 : IsOpen {y : E k | ∑ i : s, f y i < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).comp f.continuous)
        continuous_const
    exact h1.inter h2
  have hU_sub : U ⊆ K := by
    intro y hy
    let w : Option s → ℝ := fun o =>
      match o with
      | none => 1 - ∑ i : s, f y i
      | some i => f y i
    let z : Option s → E k := fun o =>
      match o with
      | none => 0
      | some i => (i : E k)
    have hw_nn : ∀ o ∈ (univ : Finset (Option s)), 0 ≤ w o := fun o _ => by
      cases o with
      | none => dsimp only [w]; linarith [hy.2]
      | some i => exact (hy.1 i).le
    have hw_sum : ∑ o : Option s, w o = 1 := by
      rw [Fintype.sum_option]
      dsimp only [w]
      ring
    have hz_mem : ∀ o ∈ (univ : Finset (Option s)), z o ∈ K := fun o _ => by
      cases o with
      | none => exact h0
      | some i => exact hsK i.property
    have hy_eq : ∑ o : Option s, w o • z o = y := by
      rw [Fintype.sum_option]
      dsimp only [w, z]
      rw [smul_zero, zero_add]
      have hrepr := b.sum_equivFun y
      have hb_val : ∀ i : s, b i = (i : E k) := fun i => by simp [b]
      simp_rw [hb_val] at hrepr
      exact hrepr
    rw [← hy_eq]
    exact hconv.sum_mem hw_nn hw_sum hz_mem
  let y₀ : E k := ∑ i : s, ((Fintype.card s + 1 : ℝ)⁻¹) • b i
  have hy₀_coord : ∀ i : s, f y₀ i = (Fintype.card s + 1 : ℝ)⁻¹ := fun i => by
    change b.equivFun y₀ i = _
    simp only [y₀, map_sum, map_smul, Module.Basis.equivFun_self, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', mem_univ, ite_true]
  have hy₀_mem : y₀ ∈ U := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hy₀_coord i]
      positivity
    · simp_rw [hy₀_coord]
      rw [sum_const, card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Fintype.card s : ℝ) + 1 := by positivity
      rw [← div_eq_mul_inv, div_lt_one hpos]
      linarith
  exact ⟨y₀, interior_maximal hU_sub hU_open hy₀_mem⟩

private theorem body_closure_interior_eq {k : ℕ} {K : Set (E k)} (hcomp : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) : closure (interior K) = K := by
  refine subset_antisymm ?_ ?_
  · exact (closure_mono interior_subset).trans hcomp.isClosed.closure_eq.subset
  · intro y hy
    obtain ⟨z, hz⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨r, hr, hball⟩ := hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hdist_pos : 0 < ‖z - y‖ + 1 := by linarith [norm_nonneg (z - y)]
    let t : ℝ := min 1 (ε / (2 * (‖z - y‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le : t ≤ 1 := min_le_left _ _
    let w : E k := (1 - t) • y + t • z
    have hw_int : w ∈ interior K := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨t * r, mul_pos ht_pos hr, fun u hu => ?_⟩
      let z' : E k := z + t⁻¹ • (u - w)
      have hz'_mem : z' ∈ K := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
        have hu' : ‖u - w‖ < t * r := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        rw [inv_mul_lt_iff₀ ht_pos]
        exact hu'
      have hu_eq : u = (1 - t) • y + t • z' := by
        simp only [z', w, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        abel
      rw [hu_eq]
      exact hconv hy hz'_mem (by linarith) ht_pos.le (by ring)
    refine ⟨w, hw_int, ?_⟩
    rw [dist_eq_norm]
    have hsub : y - w = (-t) • (z - y) := by simp only [w]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have ht_le2 : t ≤ ε / (2 * (‖z - y‖ + 1)) := min_le_right _ _
    calc t * ‖z - y‖ ≤ (ε / (2 * (‖z - y‖ + 1))) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right ht_le2 (norm_nonneg _)
      _ < (ε / (2 * (‖z - y‖ + 1))) * (2 * (‖z - y‖ + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          linarith [norm_nonneg (z - y)]
      _ = ε := div_mul_cancel₀ ε (by positivity)

private theorem body_frontier_pure {k : ℕ} {K : Set (E k)} (hcomp : IsCompact K)
    (hconv : Convex ℝ K) (hint : (interior K).Nonempty) (hne : K.Nonempty)
    (hface : ∀ (q : Question (bodySpace K hconv hne))
      (x₁ x₀ : (bodySpace K hconv hne).states) (hq₁ : q.yes x₁ = 1),
      q.yes x₀ = 0 →
      Subsingleton ((bodySpace K hconv hne).zeroFace q.negate
        ⟨x₁, by simp [Question.negate, hq₁]⟩).states)
    {x : E k} (hx : x ∈ frontier K) :
    ∃ hxK : x ∈ K, (bodySpace K hconv hne).Pure ⟨x, hxK⟩ := by
  have hxK : x ∈ K := by
    have := hx.1
    rwa [hcomp.isClosed.closure_eq] at this
  have hx_nint : x ∉ interior K := hx.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx_nint
  have hf_le : ∀ y ∈ K, f y ≤ f x := by
    intro y hy
    rw [← body_closure_interior_eq hcomp hconv hint] at hy
    have hcl : IsClosed {z : E k | f z ≤ f x} := isClosed_le f.continuous continuous_const
    exact closure_minimal (fun z hz => (hf z hz).le) hcl hy
  obtain ⟨z, hz⟩ := hint
  have hfz : f z < f x := hf z hz
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hcomp.exists_isMinOn hne f.continuous.continuousOn
  have hm_lt : f x₀ < f x := (hx₀min (interior_subset hz)).trans_lt hfz
  have hden : 0 < f x - f x₀ := sub_pos.2 hm_lt
  let q : Question (bodySpace K hconv hne) :=
    { yes := fun y => (f y.val - f x₀) / (f x - f x₀)
      nonneg := fun y => div_nonneg (sub_nonneg.2 (hx₀min y.property)) hden.le
      le_one := fun y => (div_le_one hden).2 (sub_le_sub_right (hf_le y.val y.property) _)
      yes_mix := fun y₁ y₂ a b ha hb hab => by
        simp only [bodySpace, StateSpace.mix, map_add, map_smul, smul_eq_mul]
        have hnum : a * f y₁.val + b * f y₂.val - f x₀ =
            a * (f y₁.val - f x₀) + b * (f y₂.val - f x₀) := by
          linear_combination f x₀ * hab
        rw [hnum, add_div, mul_div_assoc, mul_div_assoc] }
  have hqx : q.yes ⟨x, hxK⟩ = 1 := div_self hden.ne'
  have hqx₀ : q.yes ⟨x₀, hx₀K⟩ = 0 := by simp [q]
  have hsub := hface q ⟨x, hxK⟩ ⟨x₀, hx₀K⟩ hqx hqx₀
  refine ⟨hxK, fun ω₁ ω₂ a b ha hb hab hm => ?_⟩
  have hmix := q.yes_mix ω₁ ω₂ a b ha.le hb.le hab
  rw [← hm, hqx] at hmix
  have hq1 : q.yes ω₁ = 1 := by nlinarith [q.le_one ω₁, q.le_one ω₂]
  have hq2 : q.yes ω₂ = 1 := by nlinarith [q.le_one ω₁, q.le_one ω₂]
  have hnegx : q.negate.yes ⟨x, hxK⟩ = 0 := by simp [Question.negate, hqx]
  let p₁ : ((bodySpace K hconv hne).zeroFace q.negate ⟨⟨x, hxK⟩, hnegx⟩).states :=
    ⟨ω₁.val, ω₁.property, by simp [Question.negate, hq1]⟩
  let p₂ : ((bodySpace K hconv hne).zeroFace q.negate ⟨⟨x, hxK⟩, hnegx⟩).states :=
    ⟨ω₂.val, ω₂.property, by simp [Question.negate, hq2]⟩
  have heq : p₁ = p₂ := Subsingleton.elim p₁ p₂
  exact Subtype.ext (congrArg (fun p => p.val) heq)

private theorem body_motion_affineEquiv {k : ℕ} {K : Set (E k)} (hcomp : IsCompact K)
    (hconv : Convex ℝ K) (h0 : (0 : E k) ∈ K) (hspan : Submodule.span ℝ K = ⊤)
    (φ : Motion (bodySpace K hconv ⟨0, h0⟩)) (t : ℝ) :
    ∃ A : E k ≃ᵃ[ℝ] E k, (∀ x : (bodySpace K hconv ⟨0, h0⟩).states,
      A x.val = (φ.flow t x).val) ∧ A '' K = K := by
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : E k)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => by
    have hx' : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hx
    exact hx'.trans (le_max_left _ _)
  have mkAff : ∀ s : ℝ, ∃ A : E k →ᵃ[ℝ] E k,
      ∀ x : (bodySpace K hconv ⟨0, h0⟩).states, A x.val = (φ.flow s x).val := by
    intro s
    have hcoord : ∀ i : Fin k, ∃ a : E k →ᵃ[ℝ] ℝ,
        ∀ x : (bodySpace K hconv ⟨0, h0⟩).states, (φ.flow s x).val i = a x.val := by
      intro i
      let qi : Question (bodySpace K hconv ⟨0, h0⟩) :=
        { yes := fun x => (x.val i + R) / (2 * R)
          nonneg := fun x => by
            have habs : |x.val i| ≤ R :=
              (PiLp.norm_apply_le x.val i).trans (hK_norm x.val x.property)
            exact div_nonneg (by linarith [(abs_le.1 habs).1]) (by linarith)
          le_one := fun x => by
            have habs : |x.val i| ≤ R :=
              (PiLp.norm_apply_le x.val i).trans (hK_norm x.val x.property)
            rw [div_le_one (by linarith)]
            linarith [(abs_le.1 habs).2]
          yes_mix := fun x y a b ha hb hab => by
            simp only [bodySpace, StateSpace.mix, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hnum : a * x.val i + b * y.val i + R =
                a * (x.val i + R) + b * (y.val i + R) := by
              linear_combination -R * hab
            rw [hnum, add_div, mul_div_assoc, mul_div_assoc] }
      obtain ⟨ai, hai⟩ := (φ.pull s qi).exists_affineMap
      refine ⟨(2 * R) • ai - AffineMap.const ℝ (E k) R, fun x => ?_⟩
      have h1 : ((φ.flow s x).val i + R) / (2 * R) = ai x.val := hai x
      change (φ.flow s x).val i = 2 * R * ai x.val - R
      have h2R : 2 * R ≠ 0 := by linarith
      rw [← h1]
      field_simp [h2R]
      ring
    choose a ha using hcoord
    let L : E k →ₗ[ℝ] E k :=
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ
        LinearMap.pi fun i => (a i).linear
    let c : E k := WithLp.toLp 2 fun i => a i 0
    refine ⟨L.toAffineMap + AffineMap.const ℝ (E k) c, fun x => ?_⟩
    ext i
    rw [ha i x]
    change (a i).linear x.val + a i 0 = a i x.val
    have hv := (a i).map_vadd 0 x.val
    simp only [vadd_eq_add, add_zero] at hv
    linarith
  obtain ⟨A, hA⟩ := mkAff t
  obtain ⟨B, hB⟩ := mkAff (-t)
  have hBA_K : ∀ x ∈ K, B (A x) = x := fun x hx => by
    rw [hA ⟨x, hx⟩, hB (φ.flow t ⟨x, hx⟩)]
    have h0' := φ.flow_add (-t) t ⟨x, hx⟩
    rw [neg_add_cancel, φ.flow_zero] at h0'
    exact congrArg Subtype.val h0'.symm
  have hAB_K : ∀ x ∈ K, A (B x) = x := fun x hx => by
    rw [hB ⟨x, hx⟩, hA (φ.flow (-t) ⟨x, hx⟩)]
    have h0' := φ.flow_add t (-t) ⟨x, hx⟩
    rw [add_neg_cancel, φ.flow_zero] at h0'
    exact congrArg Subtype.val h0'.symm
  have hBA_lin : B.linear.comp A.linear = LinearMap.id := by
    refine LinearMap.ext_on hspan fun x hx => ?_
    have h1 := (B.comp A).map_vadd 0 x
    simp only [AffineMap.comp_apply, AffineMap.comp_linear, vadd_eq_add, add_zero,
      hBA_K x hx, hBA_K 0 h0] at h1
    simpa using h1.symm
  have hAB_lin : A.linear.comp B.linear = LinearMap.id := by
    refine LinearMap.ext_on hspan fun x hx => ?_
    have h1 := (A.comp B).map_vadd 0 x
    simp only [AffineMap.comp_apply, AffineMap.comp_linear, vadd_eq_add, add_zero,
      hAB_K x hx, hAB_K 0 h0] at h1
    simpa using h1.symm
  have hBA : ∀ y : E k, B (A y) = y := fun y => by
    have h1 := (B.comp A).map_vadd 0 y
    simp only [AffineMap.comp_apply, AffineMap.comp_linear, hBA_lin, LinearMap.id_apply,
      vadd_eq_add, add_zero, hBA_K 0 h0] at h1
    exact h1
  have hAB : ∀ y : E k, A (B y) = y := fun y => by
    have h1 := (A.comp B).map_vadd 0 y
    simp only [AffineMap.comp_apply, AffineMap.comp_linear, hAB_lin, LinearMap.id_apply,
      vadd_eq_add, add_zero, hAB_K 0 h0] at h1
    exact h1
  let Ae : E k ≃ᵃ[ℝ] E k :=
    { toFun := A
      invFun := B
      left_inv := hBA
      right_inv := hAB
      linear := LinearEquiv.ofLinearMap A.linear B.linear hAB_lin hBA_lin
      map_vadd' := fun p v => A.map_vadd p v }
  refine ⟨Ae, hA, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change A x ∈ K
    rw [hA ⟨x, hx⟩]
    exact (φ.flow t ⟨x, hx⟩).property
  · intro hy
    refine ⟨B y, ?_, hAB y⟩
    rw [hB ⟨y, hy⟩]
    exact (φ.flow (-t) ⟨y, hy⟩).property

private theorem body_addHaar_centroid {k : ℕ} {K : Set (E k)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ∃ c : E k, c ∈ interior K ∧
      ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K →
        MeasureTheory.Measure.map A.linear
          (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (E k)) =
          MeasureTheory.Measure.addHaar ∧ A c = c := by
  let μ : MeasureTheory.Measure (E k) := MeasureTheory.Measure.addHaar
  have hK_meas : MeasurableSet K := hcomp.isClosed.measurableSet
  have hvol_pos : 0 < μ K := by
    obtain ⟨z, hz⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
    obtain ⟨r, hr, hball⟩ := hz
    exact lt_of_lt_of_le (Metric.measure_ball_pos μ z hr) (MeasureTheory.measure_mono hball)
  have hvol_lt : μ K < ⊤ := hcomp.measure_lt_top
  let volK : ℝ := (μ K).toReal
  have hvolK_pos : 0 < volK := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hmap_lin_eq : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K →
      MeasureTheory.Measure.map A.linear μ = μ := by
    intro A hAK
    have hA_eq : (A : E k → E k) = (fun y => y + A 0) ∘ (A.linear : E k → E k) := by
      funext x
      have hv := A.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      simpa [Function.comp] using hv
    have htr_meas : μ (A '' K) = μ (A.linear '' K) := by
      rw [hA_eq, Set.image_comp]
      have hpre : (fun y : E k => y + A 0) '' (A.linear '' K) =
          (fun y : E k => y + (-A 0)) ⁻¹' (A.linear '' K) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rwa [← hxy, add_neg_cancel_right],
          fun hy => ⟨y + -A 0, hy, by simp⟩⟩
      rw [hpre]
      have := congrArg (fun ν : MeasureTheory.Measure (E k) => ν (A.linear '' K))
        (MeasureTheory.map_add_right_eq_self μ (-A 0))
      have hmeasL : MeasurableSet (A.linear '' K) :=
        (hcomp.image A.linear.toContinuousLinearEquiv.continuous).isClosed.measurableSet
      rw [MeasureTheory.Measure.map_apply (measurable_add_const (-A 0)) hmeasL] at this
      exact this
    have hlin_meas : μ (A.linear '' K) =
        ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * μ K :=
      MeasureTheory.Measure.addHaar_image_linearMap μ A.linear.toLinearMap K
    rw [hAK] at htr_meas
    rw [← htr_meas] at hlin_meas
    have hdet_one_enn : ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| = 1 := by
      have h1 : ENNReal.ofReal |LinearMap.det A.linear.toLinearMap| * μ K = 1 * μ K := by
        rw [one_mul, ← hlin_meas]
      exact (ENNReal.mul_left_inj hvol_pos.ne' hvol_lt.ne).1 h1
    have hdet_abs : |LinearMap.det A.linear.toLinearMap| = 1 := by
      have h := congrArg ENNReal.toReal hdet_one_enn
      rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at h
      exact h
    have hdet_ne : LinearMap.det A.linear.toLinearMap ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet_abs
      norm_num at hdet_abs
    change MeasureTheory.Measure.map A.linear.toLinearMap μ = μ
    rw [MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet_ne,
      abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]
  have hmap_eq : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K → MeasureTheory.Measure.map A μ = μ := by
    intro A hAK
    have hA_eq : (A : E k → E k) = (fun y => y + A 0) ∘ (A.linear : E k → E k) := by
      funext x
      have hv := A.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      simpa [Function.comp] using hv
    have hmeas_lin : Measurable (A.linear : E k → E k) :=
      A.linear.toContinuousLinearEquiv.continuous.measurable
    rw [hA_eq, ← MeasureTheory.Measure.map_map (measurable_add_const (A 0)) hmeas_lin,
      hmap_lin_eq A hAK, MeasureTheory.map_add_right_eq_self μ (A 0)]
  have hA_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : E k ≃ᵃ[ℝ] E k), A '' K = K → ∀ f : E k → F,
      ∫ x in K, f (A x) ∂μ = ∫ y in K, f y ∂μ := by
    intro F _ _ A hAK f
    let eA : E k ≃ᵐ E k := (A.toContinuousAffineEquiv.toHomeomorph).toMeasurableEquiv
    have heA_coe : (eA : E k → E k) = A := by
      funext x
      simp only [eA, Homeomorph.toMeasurableEquiv_coe]
      exact congrFun (AffineEquiv.coe_toContinuousAffineEquiv A) x
    have hpre : eA ⁻¹' K = K := by
      ext x
      simp only [Set.mem_preimage, heA_coe]
      constructor
      · intro hx
        have : A x ∈ A '' K := hAK.symm ▸ hx
        rcases this with ⟨y, hy, hyx⟩
        exact A.injective hyx ▸ hy
      · intro hx
        exact hAK ▸ ⟨x, hx, rfl⟩
    have h1 := MeasureTheory.setIntegral_map_equiv (μ := μ) eA f K
    have hmapA : MeasureTheory.Measure.map eA μ = μ := by
      rw [heA_coe]
      exact hmap_eq A hAK
    rw [hmapA, hpre, heA_coe] at h1
    exact h1.symm
  let c : E k := volK⁻¹ • ∫ x in K, x ∂μ
  have hId_int : MeasureTheory.IntegrableOn (fun x : E k => x) K μ :=
    continuous_id.continuousOn.integrableOn_compact hcomp
  have hc_int : c ∈ interior K := by
    by_contra hc_nint
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hc_nint
    have hf_le : ∀ y ∈ K, f y ≤ f c := by
      intro y hy
      rw [← body_closure_interior_eq hcomp hconv hint] at hy
      exact closure_minimal (fun z hz => (hf z hz).le)
        (isClosed_le f.continuous continuous_const) hy
    let g : E k → ℝ := fun y => f c - f y
    have hg_int : MeasureTheory.IntegrableOn g K μ :=
      (continuous_const.sub f.continuous).continuousOn.integrableOn_compact hcomp
    have hg_zero : ∫ y in K, g y ∂μ = 0 := by
      have h1 : ∫ y in K, (f c - f y) ∂μ = (∫ _ in K, f c ∂μ) - ∫ y in K, f y ∂μ :=
        MeasureTheory.integral_sub (MeasureTheory.integrableOn_const hvol_lt.ne)
          (f.continuous.continuousOn.integrableOn_compact hcomp)
      have h2 : ∫ _ in K, f c ∂μ = volK * f c := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        rfl
      have h3 : ∫ y in K, f y ∂μ = f (∫ y in K, y ∂μ) :=
        f.integral_comp_comm hId_int
      have h4 : f (∫ y in K, y ∂μ) = volK * f c := by
        have hce : ∫ y in K, y ∂μ = volK • c := by
          simp only [c, smul_smul, mul_inv_cancel₀ hvolK_pos.ne', one_smul]
        rw [hce, map_smul, smul_eq_mul]
      dsimp only [g]
      linarith
    have hg_pos : 0 < ∫ y in K, g y ∂μ := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (MeasureTheory.ae_restrict_of_forall_mem hK_meas fun y hy => sub_nonneg.2 (hf_le y hy))
        hg_int]
      have hsub : interior K ⊆ Function.support g ∩ K := fun y hy =>
        ⟨ne_of_gt (sub_pos.2 (hf y hy)), interior_subset hy⟩
      obtain ⟨z, hz⟩ := hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
      obtain ⟨r, hr, hball⟩ := hz
      have hbi : Metric.ball z r ⊆ interior K := interior_maximal hball Metric.isOpen_ball
      exact lt_of_lt_of_le (Metric.measure_ball_pos μ z hr)
        (MeasureTheory.measure_mono (hbi.trans hsub))
    linarith
  have hc_fix : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K → A c = c := by
    intro A hAK
    have h1 := hA_int A hAK (fun x : E k => x)
    have hA_split : ∀ x : E k, A x = A.linear x + A 0 := fun x => by
      have hv := A.map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      exact hv
    have h2 : ∫ x in K, A x ∂μ = A.linear (∫ x in K, x ∂μ) + volK • A 0 := by
      have hA_fun : (fun x : E k => A x) = fun x => A.linear x + A 0 := funext hA_split
      have hAL_int : MeasureTheory.IntegrableOn (fun x : E k => A.linear x) K μ :=
        A.linear.toContinuousLinearEquiv.continuous.continuousOn.integrableOn_compact hcomp
      have hAL_comm : ∫ x in K, A.linear x ∂μ = A.linear (∫ x in K, x ∂μ) :=
        A.linear.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hId_int
      rw [hA_fun, MeasureTheory.integral_add hAL_int (MeasureTheory.integrableOn_const hvol_lt.ne),
        hAL_comm, MeasureTheory.setIntegral_const]
      rfl
    have h3 : A.linear (volK • c) + volK • A 0 = volK • c := by
      have hce : ∫ x in K, x ∂μ = volK • c := by
        simp only [c, smul_smul, mul_inv_cancel₀ hvolK_pos.ne', one_smul]
      rw [← hce, ← h2]
      exact h1
    have h4 : volK • A c = volK • c := by
      rw [hA_split c, smul_add, ← map_smul]
      exact h3
    exact smul_right_injective (E k) hvolK_pos.ne' h4
  exact ⟨c, hc_int, fun A hAK => ⟨hmap_lin_eq A hAK, hc_fix A hAK⟩⟩

private noncomputable def spectralDiag {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (E k))
    (w : Fin k → ℝ) : E k →ₗ[ℝ] E k where
  toFun v := ∑ i : Fin k, (w i * inner ℝ (b i) v) • b i
  map_add' u v := by simp_rw [inner_add_right, mul_add, add_smul, sum_add_distrib]
  map_smul' a v := by
    simp_rw [inner_smul_right, smul_sum, smul_smul]
    refine sum_congr rfl fun i _ => ?_
    congr 1; simp only [RingHom.id_apply]; ring

private theorem spectralDiag_basis {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (E k))
    (w : Fin k → ℝ) (i : Fin k) : spectralDiag b w (b i) = w i • b i := by
  change ∑ j : Fin k, (w j * inner ℝ (b j) (b i)) • b j = _
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  · intro j _ hji
    rw [b.orthonormal.2 hji, mul_zero, zero_smul]
  · intro h; exact absurd (mem_univ i) h

private theorem spectralDiag_isSymmetric {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ (E k))
    (w : Fin k → ℝ) : (spectralDiag b w).IsSymmetric := fun u v => by
  simp only [spectralDiag, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, conj_trivial]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) u]
  ring

private theorem symm_pos_whitening {k : ℕ} (covOp : E k →ₗ[ℝ] E k)
    (hcov_symm : covOp.IsSymmetric)
    (hcov_pos : ∀ u : E k, u ≠ 0 → 0 < inner ℝ u (covOp u)) :
    ∃ T : E k ≃ₗ[ℝ] E k, ∀ L : E k ≃ₗ[ℝ] E k,
      (∀ u : E k, inner ℝ (L.toLinearMap.adjoint u) (covOp (L.toLinearMap.adjoint u)) =
        inner ℝ u (covOp u)) →
      ∀ x : E k, ‖T (L x)‖ = ‖T x‖ := by
  let hn : Module.finrank ℝ (E k) = k := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin k) ℝ (E k) := hcov_symm.eigenvectorBasis hn
  let lam : Fin k → ℝ := hcov_symm.eigenvalues hn
  have hlam_pos : ∀ i : Fin k, 0 < lam i := fun i => by
    have hbi_ne : b i ≠ 0 := by
      intro h0
      have h1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hp := hcov_pos (b i) hbi_ne
    have heig : covOp (b i) = lam i • b i := hcov_symm.apply_eigenvectorBasis hn i
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      at hp
    exact hp
  let Tlin : E k →ₗ[ℝ] E k := spectralDiag b (fun i => (Real.sqrt (lam i))⁻¹)
  let Tinv : E k →ₗ[ℝ] E k := spectralDiag b (fun i => Real.sqrt (lam i))
  have hT_Tinv : Tlin ∘ₗ Tinv = LinearMap.id := by
    refine b.toBasis.ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, OrthonormalBasis.coe_toBasis,
      Tlin, Tinv, spectralDiag_basis, map_smul, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (hlam_pos i)).ne', one_smul]
  have hTinv_T : Tinv ∘ₗ Tlin = LinearMap.id := by
    refine b.toBasis.ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, OrthonormalBasis.coe_toBasis,
      Tlin, Tinv, spectralDiag_basis, map_smul, smul_smul]
    rw [inv_mul_cancel₀ (Real.sqrt_pos.2 (hlam_pos i)).ne', one_smul]
  have hTinv_sq : Tinv ∘ₗ Tinv = covOp := by
    refine b.toBasis.ext fun i => ?_
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, Tinv, spectralDiag_basis,
      map_smul, smul_smul, Real.mul_self_sqrt (hlam_pos i).le]
    exact (hcov_symm.apply_eigenvectorBasis hn i).symm
  have hT_symm : Tlin.IsSymmetric := spectralDiag_isSymmetric b _
  have hTinv_symm : Tinv.IsSymmetric := spectralDiag_isSymmetric b _
  have hTinv_norm : ∀ u : E k, ‖Tinv u‖ ^ 2 = inner ℝ u (covOp u) := fun u => by
    rw [← real_inner_self_eq_norm_sq, hTinv_symm]
    have h1 : Tinv (Tinv u) = covOp u := LinearMap.congr_fun hTinv_sq u
    rw [h1]
  let T : E k ≃ₗ[ℝ] E k := LinearEquiv.ofLinearMap Tlin Tinv hT_Tinv hTinv_T
  refine ⟨T, fun L hL x => ?_⟩
  let S : E k →ₗ[ℝ] E k := Tinv ∘ₗ L.toLinearMap.adjoint ∘ₗ Tlin
  let Sinv : E k →ₗ[ℝ] E k := Tinv ∘ₗ L.symm.toLinearMap.adjoint ∘ₗ Tlin
  have hS_norm : ∀ z : E k, ‖S z‖ = ‖z‖ := fun z => by
    have hsq : ‖S z‖ ^ 2 = ‖z‖ ^ 2 := by
      change ‖Tinv (L.toLinearMap.adjoint (Tlin z))‖ ^ 2 = ‖z‖ ^ 2
      rw [hTinv_norm, hL (Tlin z), ← hTinv_norm]
      have h1 : Tinv (Tlin z) = z := LinearMap.congr_fun hTinv_T z
      rw [h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hS_inner : ∀ a b : E k, inner ℝ (S a) (S b) = inner ℝ a b := fun a b => by
    have h1 : ‖S (a + b)‖ ^ 2 = ‖a + b‖ ^ 2 := by rw [hS_norm]
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hS_norm a, hS_norm b] at h1
    linarith
  have hS_Sinv : ∀ y : E k, S (Sinv y) = y := fun y => by
    have hT1 : Tlin (Tinv (L.symm.toLinearMap.adjoint (Tlin y))) =
        L.symm.toLinearMap.adjoint (Tlin y) := LinearMap.congr_fun hT_Tinv _
    have hLadj : L.toLinearMap.adjoint (L.symm.toLinearMap.adjoint (Tlin y)) = Tlin y := by
      refine ext_inner_left ℝ fun u => ?_
      rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
      have hlu : L.symm.toLinearMap (L.toLinearMap u) = u := L.symm_apply_apply u
      rw [hlu]
    change Tinv (L.toLinearMap.adjoint (Tlin (Tinv (L.symm.toLinearMap.adjoint (Tlin y))))) = y
    rw [hT1, hLadj]
    exact LinearMap.congr_fun hTinv_T y
  let y : E k := T x
  have hMy_eq : Tlin (L (Tinv y)) = Sinv y := by
    refine ext_inner_right ℝ fun z => ?_
    calc inner ℝ (Tlin (L (Tinv y))) z
        = inner ℝ (L (Tinv y)) (Tlin z) := hT_symm _ _
      _ = inner ℝ (Tinv y) (L.toLinearMap.adjoint (Tlin z)) :=
          (LinearMap.adjoint_inner_right L.toLinearMap (Tinv y) (Tlin z)).symm
      _ = inner ℝ y (Tinv (L.toLinearMap.adjoint (Tlin z))) := hTinv_symm _ _
      _ = inner ℝ (S (Sinv y)) (S z) := by rw [hS_Sinv y]; rfl
      _ = inner ℝ (Sinv y) z := hS_inner (Sinv y) z
  have hTx : Tlin (L (Tinv y)) = T (L x) := by
    change Tlin (L (Tinv (Tlin x))) = Tlin (L x)
    have h1 : Tinv (Tlin x) = x := LinearMap.congr_fun hTinv_T x
    rw [h1]
  rw [← hTx, hMy_eq]
  have h1 := hS_norm (Sinv y)
  rw [hS_Sinv y] at h1
  exact h1.symm

private theorem body_centroid_and_covariance_whitening {k : ℕ} {K : Set (E k)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ∃ (c : E k) (T : E k ≃ₗ[ℝ] E k),
      c ∈ interior K ∧
      (∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K → A c = c ∧ ∀ x : E k, ‖T (A.linear x)‖ = ‖T x‖) := by
  let μ : MeasureTheory.Measure (E k) := MeasureTheory.Measure.addHaar
  obtain ⟨c, hc_int, hcent⟩ := body_addHaar_centroid hcomp hconv hint
  have hmap_L_all : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K →
      MeasureTheory.Measure.map A.linear μ = μ :=
    fun A hAK => (hcent A hAK).1
  have hc_fix : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K → A c = c :=
    fun A hAK => (hcent A hAK).2
  let K₀ : Set (E k) := (fun x => x - c) '' K
  have hK₀_comp : IsCompact K₀ := hcomp.image (continuous_id.sub continuous_const)
  have hK₀_meas : MeasurableSet K₀ := hK₀_comp.isClosed.measurableSet
  have h0_int : (0 : E k) ∈ interior K₀ := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc_int ⊢
    obtain ⟨r, hr, hball⟩ := hc_int
    refine ⟨r, hr, fun y hy => ?_⟩
    refine ⟨y + c, hball ?_, by simp⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hcov_int : ∀ v : E k, MeasureTheory.IntegrableOn (fun x : E k => inner ℝ v x • x) K₀ μ :=
    fun v => (((innerSL ℝ v).continuous).smul continuous_id).continuousOn.integrableOn_compact
      hK₀_comp
  let covOp : E k →ₗ[ℝ] E k :=
    { toFun := fun v => ∫ x in K₀, inner ℝ v x • x ∂μ
      map_add' := fun u v => by
        simp_rw [inner_add_left, add_smul]
        exact MeasureTheory.integral_add (hcov_int u) (hcov_int v)
      map_smul' := fun a v => by
        simp_rw [inner_smul_left, conj_trivial, mul_smul]
        exact MeasureTheory.integral_smul a _ }
  have hcov_inner : ∀ u v : E k, inner ℝ u (covOp v) = ∫ x in K₀, inner ℝ u x * inner ℝ v x ∂μ := by
    intro u v
    change (innerSL ℝ u) (∫ x in K₀, inner ℝ v x • x ∂μ) = _
    rw [← (innerSL ℝ u).integral_comp_comm (hcov_int v)]
    refine MeasureTheory.setIntegral_congr_fun hK₀_meas fun x _ => ?_
    simp [mul_comm]
  have hcov_symm : covOp.IsSymmetric := fun u v => by
    rw [real_inner_comm v (covOp u), hcov_inner v u, hcov_inner u v]
    refine MeasureTheory.setIntegral_congr_fun hK₀_meas fun x _ => mul_comm _ _
  have hcov_pos : ∀ u : E k, u ≠ 0 → 0 < inner ℝ u (covOp u) := by
    intro u hu
    rw [hcov_inner u u]
    have hg_int : MeasureTheory.IntegrableOn (fun x : E k => inner ℝ u x * inner ℝ u x) K₀ μ :=
      ((innerSL ℝ u).continuous.mul (innerSL ℝ u).continuous).continuousOn.integrableOn_compact
        hK₀_comp
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem hK₀_meas fun x _ => mul_self_nonneg _) hg_int]
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_int
    obtain ⟨r, hr, hball⟩ := h0_int
    let p : E k := (r / 2) • (‖u‖⁻¹ • u)
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hp_ball : p ∈ Metric.ball (0 : E k) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
        norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne', mul_one]
      linarith
    have hup : 0 < inner ℝ u p := by
      simp only [p, inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
    have hopen : IsOpen ({x : E k | 0 < inner ℝ u x} ∩ Metric.ball (0 : E k) r) :=
      (isOpen_lt continuous_const (innerSL ℝ u).continuous).inter Metric.isOpen_ball
    have hp_mem : p ∈ ({x : E k | 0 < inner ℝ u x} ∩ Metric.ball (0 : E k) r) :=
      ⟨hup, hp_ball⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 hopen p hp_mem
    have hsub : Metric.ball p δ ⊆
        Function.support (fun x : E k => inner ℝ u x * inner ℝ u x) ∩ K₀ :=
      fun x hx => ⟨mul_ne_zero (hδball hx).1.ne' (hδball hx).1.ne', hball (hδball hx).2⟩
    exact lt_of_lt_of_le (Metric.measure_ball_pos μ p hδ) (MeasureTheory.measure_mono hsub)
  have hL_quad : ∀ A : E k ≃ᵃ[ℝ] E k, A '' K = K → ∀ u : E k,
      inner ℝ (A.linear.toLinearMap.adjoint u) (covOp (A.linear.toLinearMap.adjoint u)) =
        inner ℝ u (covOp u) := by
    intro A hAK u
    have hAc : A c = c := hc_fix A hAK
    have hLK₀ : A.linear '' K₀ = K₀ := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨A x, hAK ▸ ⟨x, hx, rfl⟩, ?_⟩
        have hv := A.map_vadd c (x - c)
        simp only [vadd_eq_add, sub_add_cancel, hAc] at hv
        change A x - c = A.linear (x - c)
        rw [hv, add_sub_cancel_right]
      · rintro ⟨z, hz, rfl⟩
        have hAz : A.symm z ∈ K := by
          have : z ∈ A '' K := hAK.symm ▸ hz
          rcases this with ⟨x, hx, rfl⟩
          simpa using hx
        refine ⟨A.symm z - c, ⟨A.symm z, hAz, rfl⟩, ?_⟩
        have hv := A.map_vadd c (A.symm z - c)
        simp only [vadd_eq_add, sub_add_cancel, AffineEquiv.apply_symm_apply, hAc] at hv
        change A.linear (A.symm z - c) = z - c
        exact eq_sub_of_add_eq hv.symm
    rw [hcov_inner, hcov_inner]
    let eL : E k ≃ᵐ E k := (A.linear.toContinuousLinearEquiv.toHomeomorph).toMeasurableEquiv
    have heL_coe : (eL : E k → E k) = A.linear := by
      funext x
      simp only [eL, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph]
      rfl
    have hpreL : eL ⁻¹' K₀ = K₀ := by
      ext x
      simp only [Set.mem_preimage, heL_coe]
      constructor
      · intro hx
        have : A.linear x ∈ A.linear '' K₀ := hLK₀.symm ▸ hx
        rcases this with ⟨y, hy, hyx⟩
        exact A.linear.injective hyx ▸ hy
      · intro hx
        exact hLK₀ ▸ ⟨x, hx, rfl⟩
    have hintL :=
      MeasureTheory.setIntegral_map_equiv (μ := μ) eL (fun y => inner ℝ u y * inner ℝ u y) K₀
    rw [hpreL, heL_coe, hmap_L_all A hAK] at hintL
    rw [hintL]
    refine MeasureTheory.setIntegral_congr_fun hK₀_meas fun x _ => ?_
    rw [LinearMap.adjoint_inner_left]
    rfl
  obtain ⟨T, hT⟩ := symm_pos_whitening covOp hcov_symm hcov_pos
  exact ⟨c, T, hc_int, fun A hAK => ⟨hc_fix A hAK, hT A.linear (hL_quad A hAK)⟩⟩

private theorem body_eq_closedBall_of_frontier_norm_const {k : ℕ} {K : Set (E k)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (h0 : (0 : E k) ∈ interior K)
    {R : ℝ} (hR : 0 < R) (hfront : ∀ y ∈ frontier K, ‖y‖ = R) :
    K = Metric.closedBall 0 R := by
  have hray : ∀ z : E k, z ≠ 0 →
      ∃ t : ℝ, 0 < t ∧ t • z ∈ frontier K ∧
        (∀ s : ℝ, 0 ≤ s → s • z ∈ K → s ≤ t) := by
    intro z hz
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ s • z ∈ K}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset h0⟩
    obtain ⟨B, hB⟩ := hcomp.isBounded.subset_closedBall (0 : E k)
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hS_bdd : BddAbove S := by
      refine ⟨max B 0 / ‖z‖, fun s hs => ?_⟩
      have h1 : ‖s • z‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB hs.2
      rw [norm_smul, Real.norm_of_nonneg hs.1] at h1
      rw [le_div_iff₀ hzn]
      exact h1.trans (le_max_left _ _)
    let t : ℝ := sSup S
    have h0_mem : ∃ ε : ℝ, 0 < ε ∧ ε ∈ S := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
      obtain ⟨r, hr, hball⟩ := h0
      refine ⟨r / (2 * ‖z‖), by positivity, by positivity, hball ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hzn.ne']
      linarith
    obtain ⟨ε, hε, hεS⟩ := h0_mem
    have ht_pos : 0 < t := lt_of_lt_of_le hε (le_csSup hS_bdd hεS)
    have hS_closed : IsClosed S :=
      (isClosed_le continuous_const continuous_id).inter
        (hcomp.isClosed.preimage (continuous_id.smul continuous_const))
    have htS : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht_nint : t • z ∉ interior K := by
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨r, hr, hball⟩ := hint
      let δ : ℝ := r / (2 * ‖z‖)
      have hδ : 0 < δ := by positivity
      have hmem : (t + δ) • z ∈ K := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le]
        dsimp only [δ]
        field_simp [hzn.ne']
        linarith
      have hle : t + δ ≤ t := le_csSup hS_bdd ⟨by linarith, hmem⟩
      linarith
    refine ⟨t, ht_pos, ⟨subset_closure htS.2, ht_nint⟩, fun s hs hsz => le_csSup hS_bdd ⟨hs, hsz⟩⟩
  ext z
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hz : z = 0
  · subst hz
    simp [interior_subset h0, hR.le]
  · obtain ⟨t, ht_pos, ht_fr, ht_max⟩ := hray z hz
    have ht_norm : t * ‖z‖ = R := by
      have h1 := hfront (t • z) ht_fr
      rwa [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    constructor
    · intro hzK
      have h1 : 1 ≤ t := ht_max 1 zero_le_one (by simpa using hzK)
      nlinarith
    · intro hzR
      have ht_ge : 1 ≤ t := by nlinarith
      have htzK : t • z ∈ K := by
        have := ht_fr.1
        rwa [hcomp.isClosed.closure_eq] at this
      have hcomb : z = (1 - t⁻¹) • (0 : E k) + t⁻¹ • (t • z) := by
        rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      rw [hcomb]
      refine hconv (interior_subset h0) htzK ?_ (inv_nonneg.2 ht_pos.le) (by ring)
      have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht_ge
      linarith

private theorem body_sameStates_ball_of_turns {k : ℕ} (hk_pos : 0 < k) {K : Set (E k)}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0K : (0 : E k) ∈ K)
    (hK_span : Submodule.span ℝ K = ⊤) (hK_int : (interior K).Nonempty)
    (hK_face : ∀ (q : Question (bodySpace K hK_conv ⟨0, h0K⟩))
      (x₁ x₀ : (bodySpace K hK_conv ⟨0, h0K⟩).states) (hq1 : q.yes x₁ = 1),
      q.yes x₀ = 0 →
      Subsingleton ((bodySpace K hK_conv ⟨0, h0K⟩).zeroFace q.negate
        ⟨x₁, by simp [Question.negate, hq1]⟩).states)
    (hK_turns : (bodySpace K hK_conv ⟨0, h0K⟩).Turns) :
    Nonempty (SameStates (bodySpace K hK_conv ⟨0, h0K⟩) (ball k)) := by
  obtain ⟨c, T, hc_int, hT_inv⟩ := body_centroid_and_covariance_whitening hK_comp hK_conv hK_int
  let affT : E k ≃ᵃ[ℝ] E k :=
    (AffineEquiv.constVAdd ℝ (E k) (-c)).trans T.toAffineEquiv
  have haffT_apply : ∀ x : E k, affT x = T (x - c) := fun x => by
    change T (-c + x) = T (x - c)
    rw [neg_add_eq_sub]
  let K₁ : Set (E k) := affT '' K
  have hK₁_conv : Convex ℝ K₁ := hK_conv.affine_image affT.toAffineMap
  have hK₁_comp : IsCompact K₁ := hK_comp.image affT.toContinuousAffineEquiv.continuous
  have haffT_homeo : (affT.toContinuousAffineEquiv.toHomeomorph : E k → E k) = affT :=
    AffineEquiv.coe_toContinuousAffineEquiv affT
  have h0_K₁_int : (0 : E k) ∈ interior K₁ := by
    have himg : interior K₁ = affT '' interior K := by
      have h := affT.toContinuousAffineEquiv.toHomeomorph.image_interior K
      rw [haffT_homeo] at h
      exact h.symm
    rw [himg]
    exact ⟨c, hc_int, by rw [haffT_apply, sub_self, map_zero]⟩
  have h0_K₁ : (0 : E k) ∈ K₁ := interior_subset h0_K₁_int
  let eT : SameStates (bodySpace K hK_conv ⟨0, h0K⟩) (bodySpace K₁ hK₁_conv ⟨0, h0_K₁⟩) :=
    { toFun := fun x => ⟨affT x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y => ⟨affT.symm y.val, by
        rcases y.property with ⟨x, hx, hxy⟩
        rw [← hxy, affT.symm_apply_apply]
        exact hx⟩
      left_inv := fun x => Subtype.ext (affT.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (affT.apply_symm_apply y.val)
      map_mix := fun x y a b ha hb hab => by
        apply Subtype.ext
        simp only [bodySpace, StateSpace.mix, haffT_apply]
        have hsub : a • x.val + b • y.val - c = a • (x.val - c) + b • (y.val - c) := by
          have : (a + b) • c = c := by rw [hab, one_smul]
          linear_combination (norm := module) this
        rw [hsub, map_add, map_smul, map_smul] }
  have hfront_nonempty : (frontier K₁).Nonempty := by
    let e0 : E k := EuclideanSpace.single ⟨0, hk_pos⟩ 1
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congrArg (fun v : E k => v ⟨0, hk_pos⟩) h0
      simp [e0] at this
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ s • e0 ∈ K₁}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using h0_K₁⟩
    obtain ⟨B, hB⟩ := hK₁_comp.isBounded.subset_closedBall (0 : E k)
    have hS_bdd : BddAbove S := by
      refine ⟨max B 0 / ‖e0‖, fun s hs => ?_⟩
      have h1 : ‖s • e0‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB hs.2
      rw [norm_smul, Real.norm_of_nonneg hs.1] at h1
      rw [le_div_iff₀ (norm_pos_iff.2 he0_ne)]
      exact h1.trans (le_max_left _ _)
    have hS_cl : IsClosed S :=
      (isClosed_le continuous_const continuous_id).inter
        (hK₁_comp.isClosed.preimage (continuous_id.smul continuous_const))
    let t := sSup S
    have htS : t ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have ht_nint : t • e0 ∉ interior K₁ := by
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      obtain ⟨r, hr, hball⟩ := hint
      let δ : ℝ := r / (2 * ‖e0‖)
      have hδ : 0 < δ := by positivity
      have hmem : (t + δ) • e0 ∈ K₁ := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le]
        dsimp only [δ]
        field_simp [(norm_pos_iff.2 he0_ne).ne']
        linarith
      have hle : t + δ ≤ t := le_csSup hS_bdd ⟨by linarith [htS.1], hmem⟩
      linarith
    exact ⟨t • e0, subset_closure htS.2, ht_nint⟩
  obtain ⟨y₀, hy₀_fr⟩ := hfront_nonempty
  let R : ℝ := ‖y₀‖
  have hR_pos : 0 < R := by
    refine norm_pos_iff.2 fun h0 => hy₀_fr.2 ?_
    rwa [h0]
  have hfront_norm : ∀ y ∈ frontier K₁, ‖y‖ = R := by
    intro y hy_fr
    have hfr_eq : frontier K₁ = affT '' frontier K := by
      have h := affT.toContinuousAffineEquiv.toHomeomorph.image_frontier K
      rw [haffT_homeo] at h
      exact h.symm
    have hy₀_in : y₀ ∈ affT '' frontier K := hfr_eq ▸ hy₀_fr
    have hy_in : y ∈ affT '' frontier K := hfr_eq ▸ hy_fr
    obtain ⟨x₀, hx₀_fr, rfl⟩ := hy₀_in
    obtain ⟨x, hx_fr, rfl⟩ := hy_in
    obtain ⟨hx₀K, hx₀_pure⟩ := body_frontier_pure hK_comp hK_conv hK_int ⟨0, h0K⟩ hK_face hx₀_fr
    obtain ⟨hxK, hx_pure⟩ := body_frontier_pure hK_comp hK_conv hK_int ⟨0, h0K⟩ hK_face hx_fr
    obtain ⟨φK, t, hφK_t⟩ := hK_turns ⟨x₀, hx₀K⟩ ⟨x, hxK⟩ hx₀_pure hx_pure
    obtain ⟨A, hA_flow, hAK⟩ := body_motion_affineEquiv hK_comp hK_conv h0K hK_span φK t
    obtain ⟨hAc, hA_iso⟩ := hT_inv A hAK
    have hAx₀ : A x₀ = x := by
      have h1 := hA_flow ⟨x₀, hx₀K⟩
      rw [hφK_t] at h1
      exact h1
    have hsub_eq : A.linear (x₀ - c) = x - c := by
      have hv := A.map_vadd c (x₀ - c)
      simp only [vadd_eq_add, sub_add_cancel, hAx₀, hAc] at hv
      rw [hv, add_sub_cancel_right]
    dsimp only [R]
    rw [haffT_apply x, haffT_apply x₀, ← hsub_eq]
    exact hA_iso (x₀ - c)
  have hK₁_eq : K₁ = Metric.closedBall 0 R :=
    body_eq_closedBall_of_frontier_norm_const hK₁_comp hK₁_conv h0_K₁_int hR_pos hfront_norm
  let eScale : SameStates (bodySpace K₁ hK₁_conv ⟨0, h0_K₁⟩) (ball k) :=
    { toFun := fun y => ⟨R⁻¹ • y.val, by
        have hyR : ‖y.val‖ ≤ R := by
          have hy : y.val ∈ Metric.closedBall 0 R := hK₁_eq.subset y.property
          simpa [Metric.mem_closedBall, dist_zero_right] using hy
        rw [ball, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
        calc R⁻¹ * ‖y.val‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hyR (inv_nonneg.2 hR_pos.le)
          _ = 1 := inv_mul_cancel₀ hR_pos.ne'⟩
      invFun := fun z => ⟨R • z.val, by
        have hz1 : ‖z.val‖ ≤ 1 := by simpa [ball] using z.property
        change R • z.val ∈ K₁
        rw [hK₁_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hR_pos.le]
        nlinarith⟩
      left_inv := fun y => Subtype.ext (by simp [hR_pos.ne'])
      right_inv := fun z => Subtype.ext (by simp [hR_pos.ne'])
      map_mix := fun y₁ y₂ a b ha hb hab => Subtype.ext (by
        simp only [bodySpace, StateSpace.mix, smul_add, smul_smul]
        congr 1 <;> rw [mul_comm]) }
  exact ⟨eT.trans eScale⟩

theorem levelTheory_system2_ball {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    (Θ : LevelTheory V)
    (hRuleS : Θ.RuleSAt 1)
    (hClosed2 : IsClosed (Θ.system 2).states)
    (hTurns : (Θ.system 2).Turns) :
    0 < (Θ.system 2).count - 1 ∧
      Nonempty (SameStates (Θ.system 2) (ball ((Θ.system 2).count - 1))) := by
  obtain ⟨r, -, hpow⟩ := Θ.exists_count_eq_pow
  have hcnt1 : (Θ.system 1).count = 1 := by simpa using hpow 1
  have hgrow : (Θ.system 1).count < (Θ.system 2).count := Θ.grows 1 2 one_lt_two
  set k : ℕ := (Θ.system 2).count - 1 with hkdef
  have hk_pos : 0 < k := by omega
  refine ⟨hk_pos, ?_⟩
  let W := vectorSpan ℝ (Θ.system 2).states
  have hW_fin := levelTheory_vectorSpan_finrank Θ 2
  have : FiniteDimensional ℝ W := hW_fin.1
  have hW_dim : Module.finrank ℝ W = k := by
    have hW_eq : Module.finrank ℝ W + 1 = (Θ.system 2).count := hW_fin.2
    omega
  let bW : Module.Basis (Fin k) ℝ W := Module.finBasisOfFinrankEq ℝ W hW_dim
  let eW : W ≃L[ℝ] E k :=
    (bW.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm).toContinuousLinearEquiv
  obtain ⟨o, ho⟩ := (Θ.system 2).nonempty
  let toK : (Θ.system 2).states → E k :=
    fun ω => eW ⟨(ω : V 2) - o, vsub_mem_vectorSpan ℝ ω.property ho⟩
  let K : Set (E k) := Set.range toK
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ a b ha hb hab
    refine ⟨(Θ.system 2).mix ω₁ ω₂ a b ha hb hab, ?_⟩
    simp only [toK, StateSpace.mix]
    have hsub : a • (ω₁ : V 2) + b • (ω₂ : V 2) - o =
        a • ((ω₁ : V 2) - o) + b • ((ω₂ : V 2) - o) := by
      have : (a + b) • o = o := by rw [hab, one_smul]
      linear_combination (norm := module) this
    have hW_eq : (⟨a • (ω₁ : V 2) + b • (ω₂ : V 2) - o,
          vsub_mem_vectorSpan ℝ ((Θ.system 2).mix ω₁ ω₂ a b ha hb hab).property ho⟩ : W) =
        a • ⟨(ω₁ : V 2) - o, vsub_mem_vectorSpan ℝ ω₁.property ho⟩ +
          b • ⟨(ω₂ : V 2) - o, vsub_mem_vectorSpan ℝ ω₂.property ho⟩ :=
      Subtype.ext hsub
    rw [hW_eq, map_add, map_smul, map_smul]
  have h0K : (0 : E k) ∈ K := ⟨⟨o, ho⟩, by simp [toK]⟩
  have hK_comp : IsCompact K := by
    have hcompW : IsCompact ((fun w : W => o + (w : V 2)) ⁻¹' (Θ.system 2).states) := by
      have hι : Continuous (fun w : W => o + (w : V 2)) :=
        continuous_const.add continuous_subtypeVal
      have hcl : IsClosed ((fun w : W => o + (w : V 2)) ⁻¹' (Θ.system 2).states) :=
        hClosed2.preimage hι
      obtain ⟨R, hR⟩ := (levelTheory_isBounded Θ 2).subset_closedBall o
      have hbd : Bornology.IsBounded ((fun w : W => o + (w : V 2)) ⁻¹' (Θ.system 2).states) := by
        refine (Metric.isBounded_closedBall (x := (0 : W)) (r := R)).subset fun w hw => ?_
        have hw' : o + (w : V 2) ∈ Metric.closedBall o R := hR hw
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hw'
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw'
      exact Metric.isCompact_of_isClosed_isBounded hcl hbd
    have himg : K = eW '' ((fun w : W => o + (w : V 2)) ⁻¹' (Θ.system 2).states) := by
      ext y
      constructor
      · rintro ⟨ω, rfl⟩
        exact ⟨⟨(ω : V 2) - o, vsub_mem_vectorSpan ℝ ω.property ho⟩, by
          change o + ((ω : V 2) - o) ∈ (Θ.system 2).states
          simpa only [add_sub_cancel] using ω.property, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨⟨o + (w : V 2), hw⟩, ?_⟩
        simp only [toK]
        congr 1
        apply Subtype.ext
        simp
    rw [himg]
    exact hcompW.image eW.continuous
  have hK_span : Submodule.span ℝ K = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hw : (eW.symm y : V 2) ∈
        Submodule.span ℝ ((Θ.system 2).states -ᵥ (Θ.system 2).states) := by
      have hmem : (eW.symm y : V 2) ∈ vectorSpan ℝ (Θ.system 2).states := (eW.symm y).property
      rwa [vectorSpan_def] at hmem
    have hdiff : ∀ v ∈ Submodule.span ℝ ((Θ.system 2).states -ᵥ (Θ.system 2).states),
        ∃ hvW : v ∈ W, eW ⟨v, hvW⟩ ∈ Submodule.span ℝ K := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem d hd =>
        rcases hd with ⟨x, hx, y', hy', rfl⟩
        have hdW : x -ᵥ y' ∈ W := vsub_mem_vectorSpan ℝ hx hy'
        refine ⟨hdW, ?_⟩
        have hsplit : (⟨x -ᵥ y', hdW⟩ : W) =
            ⟨x - o, vsub_mem_vectorSpan ℝ hx ho⟩ - ⟨y' - o, vsub_mem_vectorSpan ℝ hy' ho⟩ := by
          apply Subtype.ext
          simp [vsub_eq_sub]
        rw [hsplit, map_sub]
        exact Submodule.sub_mem _
          (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
          (Submodule.subset_span ⟨⟨y', hy'⟩, rfl⟩)
      | zero => exact ⟨Submodule.zero_mem W, by change eW 0 ∈ _; simp⟩
      | add v₁ v₂ _ _ h₁ h₂ =>
        obtain ⟨hv₁, he₁⟩ := h₁
        obtain ⟨hv₂, he₂⟩ := h₂
        refine ⟨Submodule.add_mem W hv₁ hv₂, ?_⟩
        have : (⟨v₁ + v₂, Submodule.add_mem W hv₁ hv₂⟩ : W) = ⟨v₁, hv₁⟩ + ⟨v₂, hv₂⟩ := rfl
        rw [this, map_add]
        exact Submodule.add_mem _ he₁ he₂
      | smul a v _ hv =>
        obtain ⟨hvW, hev⟩ := hv
        refine ⟨Submodule.smul_mem W a hvW, ?_⟩
        have : (⟨a • v, Submodule.smul_mem W a hvW⟩ : W) = a • ⟨v, hvW⟩ := rfl
        rw [this, map_smul]
        exact Submodule.smul_mem _ a hev
    obtain ⟨hvW, hmem⟩ := hdiff (eW.symm y : V 2) hw
    have heq : eW ⟨(eW.symm y : V 2), hvW⟩ = y := by
      change eW (eW.symm y) = y
      exact eW.apply_symm_apply y
    rwa [heq] at hmem
  have hK_int : (interior K).Nonempty := body_nonempty_interior hK_conv h0K hK_span
  let eK : SameStates (Θ.system 2) (bodySpace K hK_conv ⟨0, h0K⟩) :=
    { toFun := fun ω => ⟨toK ω, ⟨ω, rfl⟩⟩
      invFun := fun y =>
        ⟨o + ((eW.symm y.val : W) : V 2), by
          rcases y.property with ⟨ω, hω⟩
          have h1 : eW.symm y.val = ⟨(ω : V 2) - o, vsub_mem_vectorSpan ℝ ω.property ho⟩ := by
            rw [← hω]
            exact eW.symm_apply_apply _
          rw [h1]
          simpa only [add_sub_cancel] using ω.property⟩
      left_inv := fun ω => by
        apply Subtype.ext
        change o + ((eW.symm (toK ω) : W) : V 2) = (ω : V 2)
        have h1 : eW.symm (toK ω) = ⟨(ω : V 2) - o, vsub_mem_vectorSpan ℝ ω.property ho⟩ :=
          eW.symm_apply_apply _
        rw [h1]
        simp
      right_inv := fun y => by
        apply Subtype.ext
        change eW ⟨o + ((eW.symm y.val : W) : V 2) - o, _⟩ = y.val
        convert eW.apply_symm_apply y.val
        exact add_sub_cancel_left o _
      map_mix := fun ω₁ ω₂ a b ha hb hab => by
        apply Subtype.ext
        simp only [bodySpace, StateSpace.mix, toK]
        have hsub : a • (ω₁ : V 2) + b • (ω₂ : V 2) - o =
            a • ((ω₁ : V 2) - o) + b • ((ω₂ : V 2) - o) := by
          have : (a + b) • o = o := by rw [hab, one_smul]
          linear_combination (norm := module) this
        have hW_eq : (⟨a • (ω₁ : V 2) + b • (ω₂ : V 2) - o,
              vsub_mem_vectorSpan ℝ ((Θ.system 2).mix ω₁ ω₂ a b ha hb hab).property ho⟩ : W) =
            a • ⟨(ω₁ : V 2) - o, vsub_mem_vectorSpan ℝ ω₁.property ho⟩ +
              b • ⟨(ω₂ : V 2) - o, vsub_mem_vectorSpan ℝ ω₂.property ho⟩ :=
          Subtype.ext hsub
        rw [hW_eq, map_add, map_smul, map_smul] }
  have hK_face : ∀ (q : Question (bodySpace K hK_conv ⟨0, h0K⟩))
      (x₁ x₀ : (bodySpace K hK_conv ⟨0, h0K⟩).states) (hq1 : q.yes x₁ = 1),
      q.yes x₀ = 0 →
      Subsingleton ((bodySpace K hK_conv ⟨0, h0K⟩).zeroFace q.negate
        ⟨x₁, by simp [Question.negate, hq1]⟩).states := by
    intro q x₁ x₀ hq1 hq0
    let M : Measurement (Θ.system 2) (Fin 2) :=
      { ask := fun i => if i = 0 then eK.pull q else eK.pull q.negate
        total := fun ω => by
          rw [Fin.sum_univ_two]
          simp [SameStates.pull, Question.negate] }
    let ωf : Fin 2 → (Θ.system 2).states := ![eK.toEquiv.symm x₁, eK.toEquiv.symm x₀]
    have hM_id : M.Identifies ωf := fun i => by
      fin_cases i
      · change q.yes (eK.toEquiv (eK.toEquiv.symm x₁)) = 1
        rw [eK.toEquiv.apply_symm_apply, hq1]
      · change 1 - q.yes (eK.toEquiv (eK.toEquiv.symm x₀)) = 1
        rw [eK.toEquiv.apply_symm_apply, hq0, sub_zero]
    obtain ⟨ef⟩ := hRuleS M ωf hM_id
    have : Subsingleton (Θ.system 1).states := levelTheory_system_one_subsingleton Θ
    refine ⟨fun p₁ p₂ => ?_⟩
    let s₁ : ((Θ.system 2).zeroFace (M.ask (Fin.last 1)) hM_id.exists_zero_last).states :=
      ⟨(eK.toEquiv.symm ⟨p₁.val, p₁.property.1⟩).val,
        (eK.toEquiv.symm ⟨p₁.val, p₁.property.1⟩).property, by
          change 1 - q.yes (eK.toEquiv (eK.toEquiv.symm ⟨p₁.val, p₁.property.1⟩)) = 0
          rw [eK.toEquiv.apply_symm_apply]
          exact p₁.property.2⟩
    let s₂ : ((Θ.system 2).zeroFace (M.ask (Fin.last 1)) hM_id.exists_zero_last).states :=
      ⟨(eK.toEquiv.symm ⟨p₂.val, p₂.property.1⟩).val,
        (eK.toEquiv.symm ⟨p₂.val, p₂.property.1⟩).property, by
          change 1 - q.yes (eK.toEquiv (eK.toEquiv.symm ⟨p₂.val, p₂.property.1⟩)) = 0
          rw [eK.toEquiv.apply_symm_apply]
          exact p₂.property.2⟩
    have hs_eq : s₁ = s₂ := ef.toEquiv.injective (Subsingleton.elim _ _)
    have hinv_eq : eK.toEquiv.symm ⟨p₁.val, p₁.property.1⟩ =
        eK.toEquiv.symm ⟨p₂.val, p₂.property.1⟩ :=
      Subtype.ext (congrArg (fun s => s.val) hs_eq)
    have hK_eq : (⟨p₁.val, p₁.property.1⟩ : (bodySpace K hK_conv ⟨0, h0K⟩).states) =
        ⟨p₂.val, p₂.property.1⟩ := eK.toEquiv.symm.injective hinv_eq
    exact Subtype.ext (congrArg (Subtype.val : (bodySpace K hK_conv ⟨0, h0K⟩).states → E k) hK_eq)
  have hK_turns : (bodySpace K hK_conv ⟨0, h0K⟩).Turns := fun x y hx hy => by
    obtain ⟨φ, t, ht⟩ := hTurns (eK.toEquiv.symm x) (eK.toEquiv.symm y)
      (eK.symm.pure hx) (eK.symm.pure hy)
    refine ⟨eK.move φ, t, ?_⟩
    change eK.toEquiv (φ.flow t (eK.toEquiv.symm x)) = y
    rw [ht, eK.toEquiv.apply_symm_apply]
  obtain ⟨eBall⟩ :=
    body_sameStates_ball_of_turns hk_pos hK_comp hK_conv h0K hK_span hK_int hK_face hK_turns
  exact ⟨eK.trans eBall⟩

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
  have hTurns : (Θ.system 2).Turns := fun ω ω' hω hω' => by
    obtain ⟨φ, -, t, ht, -⟩ := h₁ ω ω' hω hω'
    exact ⟨φ, t, ht⟩
  obtain ⟨-, ⟨e⟩⟩ := levelTheory_system2_ball Θ hRuleS hClosed2 hTurns
  obtain ⟨hk, φ, ψ, hmix, hprob⟩ := levelTheory_ball_isomorphic_to_qubit_mState Θ e h₁ h₂ hInt
  refine ⟨hk, ⟨?_⟩, φ, ψ, hmix, hprob⟩
  rw [← hk]
  exact e

end GeometryAndBall

section WitnessesAndContrasts

open scoped Matrix.Norms.Elementwise

private noncomputable def sameStatesOfSubsingleton {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (S : StateSpace V) (T : StateSpace W)
    [Subsingleton S.states] [Subsingleton T.states] : SameStates S T where
  toFun _ := ⟨T.nonempty.choose, T.nonempty.choose_spec⟩
  invFun _ := ⟨S.nonempty.choose, S.nonempty.choose_spec⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mix _ _ _ _ _ _ _ := Subsingleton.elim _ _

theorem quantumTheory_ruleSAt_one : quantumTheory.RuleSAt 1 := by
  intro M ω hM
  have : Subsingleton (quantumTheory.system 1).states :=
    levelTheory_system_one_subsingleton quantumTheory
  let q : Question (ball 3) := ballIsQubit.pull (M.ask 0)
  obtain ⟨a, b, hbnd, hq⟩ := ball_question q
  let x₀ : (ball 3).states := ballIsQubit.toEquiv.symm (ω 0)
  let x₁ : (ball 3).states := ballIsQubit.toEquiv.symm (ω 1)
  have hqx₀ : q.yes x₀ = 1 :=
    (congrArg (M.ask 0).yes (ballIsQubit.toEquiv.apply_symm_apply (ω 0))).trans (hM 0)
  have hqx₁ : q.yes x₁ = 0 := by
    have h01 : (M.ask 0).yes (ω 1) = 0 := by simpa using hM.yes_eq 0 1
    exact (congrArg (M.ask 0).yes (ballIsQubit.toEquiv.apply_symm_apply (ω 1))).trans h01
  have ha0 : a + inner ℝ b (x₀ : E 3) = 1 := by rw [← hq x₀, hqx₀]
  have ha1 : a + inner ℝ b (x₁ : E 3) = 0 := by rw [← hq x₁, hqx₁]
  have hdiff : inner ℝ b ((x₀ : E 3) - (x₁ : E 3)) = 1 := by
    rw [inner_sub_right]; linarith
  have hnorm_sub : ‖(x₀ : E 3) - (x₁ : E 3)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [ball_norm_le x₀, ball_norm_le x₁])
  have hbn_ge : 1 / 2 ≤ ‖b‖ := by
    have hcs := real_inner_le_norm b ((x₀ : E 3) - (x₁ : E 3))
    rw [hdiff] at hcs
    have hmul : ‖b‖ * ‖(x₀ : E 3) - (x₁ : E 3)‖ ≤ ‖b‖ * 2 :=
      mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg b)
    linarith
  have hbn_eq : ‖b‖ = 1 / 2 := le_antisymm hbnd hbn_ge
  have hb_ne : b ≠ 0 := norm_pos_iff.1 (by linarith)
  let u : E 3 := ‖b‖⁻¹ • b
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hb_ne
  have hpos_le : a + ‖b‖ ≤ 1 := by
    have h1 := q.le_one ⟨u, mem_closedBall_zero_iff.2 hu_norm.le⟩
    rw [hq] at h1
    have h2 : inner ℝ b u = ‖b‖ := by
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hbn_eq]
    linarith
  have hneg_ge : 0 ≤ a - ‖b‖ := by
    have h1 := q.nonneg ⟨-u, mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact hu_norm.le)⟩
    rw [hq] at h1
    have h2 : inner ℝ b (-u) = -‖b‖ := by
      simp only [u, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hbn_eq]
    linarith
  have ha_eq : a = 1 / 2 := by linarith
  have hface_sub : Subsingleton
      ((quantumTheory.system 2).zeroFace (M.ask (Fin.last 1)) hM.exists_zero_last).states := by
    refine ⟨fun ρ₁ ρ₂ => ?_⟩
    have huniq : ∀ ρ : ((quantumTheory.system 2).zeroFace (M.ask (Fin.last 1))
        hM.exists_zero_last).states,
        (ballIsQubit.toEquiv.symm ⟨ρ.val, ρ.property.1⟩ : E 3) = (2 : ℝ) • b := by
      intro ρ
      let y : (ball 3).states := ballIsQubit.toEquiv.symm ⟨ρ.val, ρ.property.1⟩
      have hM1 : (M.ask 1).yes ⟨ρ.val, ρ.property.1⟩ = 0 := ρ.property.2
      have htot := M.total ⟨ρ.val, ρ.property.1⟩
      rw [Fin.sum_univ_two, hM1, add_zero] at htot
      have hqy : q.yes y = 1 := by
        change (M.ask 0).yes (ballIsQubit.toEquiv (ballIsQubit.toEquiv.symm _)) = 1
        rw [ballIsQubit.toEquiv.apply_symm_apply]
        exact htot
      have hby : inner ℝ b (y : E 3) = 1 / 2 := by
        have := hq y
        linarith
      have h2b_norm : ‖(2 : ℝ) • b‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, hbn_eq]; norm_num
      have hsq : ‖(y : E 3) - (2 : ℝ) • b‖ ^ 2 = 0 := by
        have h1 := norm_sub_sq_real (y : E 3) ((2 : ℝ) • b)
        rw [real_inner_comm, inner_smul_left, h2b_norm] at h1
        simp only [conj_trivial, hby] at h1
        have hy_le : ‖(y : E 3)‖ ^ 2 ≤ 1 := by
          nlinarith [ball_norm_le y, norm_nonneg (y : E 3)]
        nlinarith [sq_nonneg ‖(y : E 3) - (2 : ℝ) • b‖]
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))
    have heq_y : ballIsQubit.toEquiv.symm ⟨ρ₁.val, ρ₁.property.1⟩ =
        ballIsQubit.toEquiv.symm ⟨ρ₂.val, ρ₂.property.1⟩ :=
      Subtype.ext ((huniq ρ₁).trans (huniq ρ₂).symm)
    have heq_s : (⟨ρ₁.val, ρ₁.property.1⟩ : (quantum (Fin 2)).states) =
        ⟨ρ₂.val, ρ₂.property.1⟩ := ballIsQubit.toEquiv.symm.injective heq_y
    exact Subtype.ext (congrArg (Subtype.val : (quantum (Fin 2)).states → _) heq_s)
  exact ⟨sameStatesOfSubsingleton _ _⟩

theorem quantumTheory_isClosed (N : ℕ) [NeZero N] :
    IsClosed (quantumTheory.system N).states := by
  have heq : (quantum (Fin N)).states =
      {ρ : Matrix (Fin N) (Fin N) ℂ | ρᴴ = ρ} ∩
        (⋂ x : Fin N → ℂ, {ρ : Matrix (Fin N) (Fin N) ℂ | 0 ≤ (star x ⬝ᵥ ρ *ᵥ x).re}) ∩
        {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.trace = 1} := by
    ext ρ
    simp only [quantum, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hP, htr⟩
      refine ⟨⟨hP.1.eq, fun x => ?_⟩, htr⟩
      exact (Complex.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hP).2 x)).1
    · rintro ⟨⟨hH, hpos⟩, htr⟩
      refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun x => ?_⟩, htr⟩
      exact Complex.nonneg_iff.2 ⟨hpos x, (IsHermitian.im_star_dotProduct_mulVec_self hH x).symm⟩
  change IsClosed (quantum (Fin N)).states
  rw [heq]
  refine ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x => isClosed_le continuous_const (Complex.continuous_re.comp ?_))).inter
    (isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const)
  have h1 : Continuous fun ρ : Matrix (Fin N) (Fin N) ℂ => star x ⬝ᵥ ρ *ᵥ x := by
    simp only [dotProduct, mulVec]
    refine continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    have hij : Continuous fun ρ : Matrix (Fin N) (Fin N) ℂ => ρ i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hij.mul continuous_const
  exact h1

theorem quantumTheory_turns : (quantumTheory.system 2).Turns := fun ω ω' hω hω' => by
  obtain ⟨φ, -, t, ht, -⟩ := quantumTheory_moves.1 ω ω' hω hω'
  exact ⟨φ, t, ht⟩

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
  intro N hN M ω hM
  let a : Fin (N + 1) → Fin (N + 1) → ℝ :=
    fun i k => (M.ask i).yes (classicalVertex (Fin (N + 1)) k)
  have ha_nn : ∀ i k, 0 ≤ a i k := fun i k => (M.ask i).nonneg _
  have ha_le : ∀ i k, a i k ≤ 1 := fun i k => (M.ask i).le_one _
  have ha_sum : ∀ k, ∑ i : Fin (N + 1), a i k = 1 := fun k => M.total (classicalVertex _ k)
  have hex : ∀ j : Fin (N + 1), ∃ k : Fin (N + 1), a j k = 1 := by
    intro j
    have hj : ∑ k : Fin (N + 1), (ω j : Fin (N + 1) → ℝ) k * a j k = 1 := by
      have h1 := classical_question_eq_sum (M.ask j) (ω j)
      rw [hM j] at h1
      exact h1.symm
    have hsum_ω : ∑ k : Fin (N + 1), (ω j : Fin (N + 1) → ℝ) k = 1 := (ω j).property.2
    have hdiff : ∑ k : Fin (N + 1), (ω j : Fin (N + 1) → ℝ) k * (1 - a j k) = 0 := by
      simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum_ω, hj, sub_self]
    have hterm_nn : ∀ k ∈ (univ : Finset (Fin (N + 1))),
        0 ≤ (ω j : Fin (N + 1) → ℝ) k * (1 - a j k) := fun k _ =>
      mul_nonneg ((ω j).property.1 k) (sub_nonneg.2 (ha_le j k))
    have hpos_ex : ∃ k : Fin (N + 1), 0 < (ω j : Fin (N + 1) → ℝ) k := by
      by_contra hall
      push Not at hall
      have hz : ∀ k, (ω j : Fin (N + 1) → ℝ) k = 0 := fun k =>
        le_antisymm (hall k) ((ω j).property.1 k)
      simp [hz] at hsum_ω
    obtain ⟨k, hk⟩ := hpos_ex
    have hk0 := (sum_eq_zero_iff_of_nonneg hterm_nn).1 hdiff k (mem_univ k)
    have h1a : 1 - a j k = 0 := (mul_eq_zero.1 hk0).resolve_left hk.ne'
    exact ⟨k, by linarith⟩
  choose f hf using hex
  have hf_zero : ∀ i j : Fin (N + 1), i ≠ j → a i (f j) = 0 := by
    intro i j hij
    have hs := ha_sum (f j)
    rw [← add_sum_erase univ _ (mem_univ j), hf j] at hs
    have h0 : ∑ r ∈ univ.erase j, a r (f j) = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun r _ => ha_nn r (f j)).1 h0 i
      (mem_erase.2 ⟨hij, mem_univ i⟩)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := hf i
    rw [hij, hf_zero i j hne] at h1
    norm_num at h1
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  have hlast_yes : ∀ p : (classical (Fin (N + 1))).states,
      (M.ask (Fin.last N)).yes p = (p : Fin (N + 1) → ℝ) (σ (Fin.last N)) := by
    intro p
    rw [classical_question_eq_sum (ι := Fin (N + 1)) (M.ask (Fin.last N)) p]
    rw [← Equiv.sum_comp σ (fun k => (p : Fin (N + 1) → ℝ) k * a (Fin.last N) k)]
    rw [Finset.sum_eq_single (Fin.last N)]
    · change (p : Fin (N + 1) → ℝ) (f (Fin.last N)) * a (Fin.last N) (f (Fin.last N)) = _
      rw [hf (Fin.last N), mul_one]
      rfl
    · intro j _ hj
      change (p : Fin (N + 1) → ℝ) (f j) * a (Fin.last N) (f j) = 0
      rw [hf_zero (Fin.last N) j (Ne.symm hj), mul_zero]
    · intro h; exact absurd (mem_univ _) h
  refine ⟨{
    toFun := fun p => ⟨fun i : Fin N => (p.val : Fin (N + 1) → ℝ) (σ i.castSucc),
      fun i => p.property.1.1 (σ i.castSucc), by
        have htot : ∑ j : Fin (N + 1), (p.val : Fin (N + 1) → ℝ) (σ j) = 1 :=
          (Equiv.sum_comp σ (fun k => (p.val : Fin (N + 1) → ℝ) k)).trans p.property.1.2
        rw [Fin.sum_univ_castSucc] at htot
        have hzero : (p.val : Fin (N + 1) → ℝ) (σ (Fin.last N)) = 0 := by
          rw [← hlast_yes ⟨p.val, p.property.1⟩]
          exact p.property.2
        linarith⟩
    invFun := fun q =>
      ⟨fun k : Fin (N + 1) =>
          if h : (σ.symm k).val < N then (q : Fin N → ℝ) ⟨(σ.symm k).val, h⟩ else 0,
        ⟨⟨fun k => by
            dsimp only
            split_ifs with h
            · exact q.property.1 _
            · exact le_rfl, by
            rw [← Equiv.sum_comp σ (fun k : Fin (N + 1) =>
              if h : (σ.symm k).val < N then (q : Fin N → ℝ) ⟨(σ.symm k).val, h⟩ else 0)]
            simp only [Equiv.symm_apply_apply]
            rw [Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin N,
                (if h : (i.castSucc : Fin (N + 1)).val < N then
                  (q : Fin N → ℝ) ⟨(i.castSucc : Fin (N + 1)).val, h⟩ else 0) =
                  (q : Fin N → ℝ) i := fun i => by
              simp [i.isLt]
            simp_rw [hcast]
            simp [q.property.2]⟩, by
          exact (hlast_yes ⟨_, _⟩).trans (by simp)⟩⟩
    left_inv := fun p => by
      apply Subtype.ext
      funext k
      have hzero : (p.val : Fin (N + 1) → ℝ) (σ (Fin.last N)) = 0 := by
        rw [← hlast_yes ⟨p.val, p.property.1⟩]
        exact p.property.2
      change (if h : (σ.symm k).val < N then
          (p.val : Fin (N + 1) → ℝ) (σ (⟨(σ.symm k).val, h⟩ : Fin N).castSucc) else 0) = p.val k
      split_ifs with h
      · have hidx : (⟨(σ.symm k).val, h⟩ : Fin N).castSucc = σ.symm k := Fin.ext rfl
        rw [hidx, Equiv.apply_symm_apply]
      · have hlast : σ.symm k = Fin.last N := by
          apply Fin.ext
          rw [Fin.val_last]
          have hlt := (σ.symm k).isLt
          omega
        have hk : k = σ (Fin.last N) := by rw [← hlast, Equiv.apply_symm_apply]
        rw [hk, hzero]
    right_inv := fun q => by
      apply Subtype.ext
      funext i
      change (if h : (σ.symm (σ i.castSucc)).val < N then
        (q : Fin N → ℝ) ⟨(σ.symm (σ i.castSucc)).val, h⟩ else 0) = (q : Fin N → ℝ) i
      simp [i.isLt]
    map_mix := fun p₁ p₂ c d hc hd hcd => by
      apply Subtype.ext
      funext i
      rfl }⟩

theorem classicalTheory_isClosed (N : ℕ) [NeZero N] :
    IsClosed (classicalTheory.system N).states := by
  have heq : (classical (Fin N)).states =
      (⋂ i : Fin N, {p : Fin N → ℝ | 0 ≤ p i}) ∩ {p : Fin N → ℝ | ∑ i : Fin N, p i = 1} := by
    ext p
    simp [classical]
  change IsClosed (classical (Fin N)).states
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

private theorem classical_pure_vertex {N : ℕ} [NeZero N] (i : Fin N) :
    (classical (Fin N)).Pure (classicalVertex (Fin N) i) := by
  intro ω₁ ω₂ a b ha hb hab hm
  have hi : a * (ω₁ : Fin N → ℝ) i + b * (ω₂ : Fin N → ℝ) i = 1 := by
    have h1 := congrFun (congrArg Subtype.val hm) i
    simpa [classicalVertex, StateSpace.mix, Pi.single_apply] using h1.symm
  have h1le : (ω₁ : Fin N → ℝ) i ≤ 1 := by
    rw [← ω₁.property.2]
    exact single_le_sum (fun j _ => ω₁.property.1 j) (mem_univ i)
  have h2le : (ω₂ : Fin N → ℝ) i ≤ 1 := by
    rw [← ω₂.property.2]
    exact single_le_sum (fun j _ => ω₂.property.1 j) (mem_univ i)
  have h1eq : (ω₁ : Fin N → ℝ) i = 1 := by nlinarith
  have h2eq : (ω₂ : Fin N → ℝ) i = 1 := by nlinarith
  have hsame : ∀ ω : (classical (Fin N)).states, (ω : Fin N → ℝ) i = 1 →
      ω = classicalVertex (Fin N) i := by
    intro ω hωi
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst hji; simpa [classicalVertex] using hωi
    · have hsum := ω.property.2
      rw [← add_sum_erase univ _ (mem_univ i), hωi] at hsum
      have h0 : ∑ k ∈ univ.erase i, (ω : Fin N → ℝ) k = 0 := by linarith
      have hj0 := (sum_eq_zero_iff_of_nonneg fun k _ => ω.property.1 k).1 h0 j
        (mem_erase.2 ⟨hji, mem_univ j⟩)
      simpa [classicalVertex, Pi.single_apply, hji] using hj0
  rw [hsame ω₁ h1eq, hsame ω₂ h2eq]

private theorem classical_pure_eq_zero_or_one {N : ℕ} [NeZero N]
    {p : (classical (Fin N)).states} (hp : (classical (Fin N)).Pure p) (i : Fin N) :
    (p : Fin N → ℝ) i = 0 ∨ (p : Fin N → ℝ) i = 1 := by
  have h0 : 0 ≤ (p : Fin N → ℝ) i := p.property.1 i
  have h1 : (p : Fin N → ℝ) i ≤ 1 := by
    rw [← p.property.2]
    exact single_le_sum (fun j _ => p.property.1 j) (mem_univ i)
  by_contra hneither
  push Not at hneither
  have hpos : 0 < (p : Fin N → ℝ) i := lt_of_le_of_ne h0 (Ne.symm hneither.1)
  have hlt1 : (p : Fin N → ℝ) i < 1 := lt_of_le_of_ne h1 hneither.2
  have hrem : 0 < 1 - (p : Fin N → ℝ) i := by linarith
  let q : (classical (Fin N)).states :=
    ⟨fun j => if j = i then 0 else (p : Fin N → ℝ) j / (1 - (p : Fin N → ℝ) i),
      fun j => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact div_nonneg (p.property.1 j) hrem.le, by
        rw [← add_sum_erase univ _ (mem_univ i)]
        simp only [ite_true, zero_add]
        have hsum : ∑ j ∈ univ.erase i, (if j = i then 0 else (p : Fin N → ℝ) j /
            (1 - (p : Fin N → ℝ) i)) =
            (∑ j ∈ univ.erase i, (p : Fin N → ℝ) j) / (1 - (p : Fin N → ℝ) i) := by
          rw [sum_div]
          refine sum_congr rfl fun j hj => ?_
          rw [ite_eq_right (Finset.mem_erase.1 hj).1]
        rw [hsum]
        have htot := p.property.2
        rw [← add_sum_erase univ _ (mem_univ i)] at htot
        have herase : ∑ j ∈ univ.erase i, (p : Fin N → ℝ) j = 1 - (p : Fin N → ℝ) i := by linarith
        rw [herase, div_self hrem.ne']⟩
  have hmix : p = (classical (Fin N)).mix (classicalVertex (Fin N) i) q
      ((p : Fin N → ℝ) i) (1 - (p : Fin N → ℝ) i) hpos.le hrem.le (by ring) := by
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst hji
      simp [StateSpace.mix, classicalVertex, q]
    · simp only [StateSpace.mix, classicalVertex, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hji, mul_zero, zero_add, ite_eq_right hji]
      field_simp [hrem.ne']
  have heq := hp (classicalVertex (Fin N) i) q _ _ hpos hrem (by ring) hmix
  have hi := congrFun (congrArg Subtype.val heq) i
  simp [classicalVertex, q] at hi

theorem classicalTheory_motion_eq_id (N : ℕ) [NeZero N]
    (φ : Motion (classicalTheory.system N)) (t : ℝ) (ω : (classicalTheory.system N).states) :
    φ.flow t ω = ω := by
  have hvert : ∀ i : Fin N, φ.flow t (classicalVertex (Fin N) i) = classicalVertex (Fin N) i := by
    intro i
    let f : ℝ → ℝ := fun s => ((classicalReading (Fin N)).ask i).yes
      (φ.flow s (classicalVertex (Fin N) i))
    have hf_cont : Continuous f := φ.continuous_yes ((classicalReading (Fin N)).ask i) _
    have hf_val : ∀ s : ℝ, f s = 0 ∨ f s = 1 := fun s =>
      classical_pure_eq_zero_or_one
        (motion_preserves_pure φ s (classical_pure_vertex i)) i
    have hf0 : f 0 = 1 :=
      (congrArg ((classicalReading (Fin N)).ask i).yes
        (φ.flow_zero (classicalVertex (Fin N) i))).trans
        (by simp [classicalReading, classicalVertex])
    have hft : f t = 1 := by
      rcases hf_val t with h0 | h1
      · exfalso
        have hhalf : ∃ s : ℝ, f s = 1 / 2 := by
          rcases le_total 0 t with hle | hle
          · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (f t) (f 0) := by
              rw [h0, hf0]; constructor <;> norm_num
            obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hle hf_cont.continuousOn hmem
            exact ⟨s, hs⟩
          · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (f t) (f 0) := by
              rw [h0, hf0]; constructor <;> norm_num
            obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hf_cont.continuousOn hmem
            exact ⟨s, hs⟩
        obtain ⟨s, hs⟩ := hhalf
        rcases hf_val s with hs0 | hs1 <;> linarith
      · exact h1
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst hji
      simpa [f, classicalReading, classicalVertex] using hft
    · have hsum := (φ.flow t (classicalVertex (Fin N) i)).property.2
      rw [← add_sum_erase univ _ (mem_univ i)] at hsum
      have hfi : (φ.flow t (classicalVertex (Fin N) i) : Fin N → ℝ) i = 1 := hft
      rw [hfi] at hsum
      have h0 : ∑ k ∈ univ.erase i, (φ.flow t (classicalVertex (Fin N) i) : Fin N → ℝ) k = 0 := by
        linarith
      have hj0 := (sum_eq_zero_iff_of_nonneg fun k _ =>
        (φ.flow t (classicalVertex (Fin N) i)).property.1 k).1 h0 j
          (mem_erase.2 ⟨hji, mem_univ j⟩)
      simpa [classicalVertex, Pi.single_apply, hji] using hj0
  apply Subtype.ext
  funext j
  have h1 : (φ.flow t ω : Fin N → ℝ) j =
      (φ.pull t ((classicalReading (Fin N)).ask j)).yes ω := rfl
  rw [h1, classical_question_eq_sum (ι := Fin N) (φ.pull t ((classicalReading (Fin N)).ask j)) ω]
  have hpull : ∀ k : Fin N,
      (φ.pull t ((classicalReading (Fin N)).ask j)).yes (classicalVertex (Fin N) k) =
        if k = j then 1 else 0 := fun k => by
    change ((classicalReading (Fin N)).ask j).yes (φ.flow t (classicalVertex (Fin N) k)) = _
    rw [hvert k]
    simp [classicalReading, classicalVertex, Pi.single_apply, eq_comm]
  simp_rw [hpull]
  simp

theorem classicalTheory_not_turns : ¬ (classicalTheory.system 2).Turns := by
  intro h
  obtain ⟨φ, t, ht⟩ := h (classicalVertex (Fin 2) 0) (classicalVertex (Fin 2) 1)
    (classical_pure_vertex 0) (classical_pure_vertex 1)
  have hid := classicalTheory_motion_eq_id 2 φ t (classicalVertex (Fin 2) 0)
  rw [hid] at ht
  have h0 := congrFun (congrArg Subtype.val ht) 0
  simp [classicalVertex] at h0

theorem classicalTheory_not_turnsFirst : ¬ (classicalTheory.pair 2 2).TurnsFirst := by
  intro h
  apply classicalTheory_not_turns
  intro ω ω' hω hω'
  obtain ⟨φ, -, t, ht, -⟩ := h ω ω' hω hω'
  exact ⟨φ, t, ht⟩

theorem classicalTheory_not_turnsSecond : ¬ (classicalTheory.pair 2 2).TurnsSecond := by
  intro h
  apply classicalTheory_not_turns
  intro ω ω' hω hω'
  obtain ⟨φ, -, t, ht, -⟩ := h ω ω' hω hω'
  exact ⟨φ, t, ht⟩

theorem classicalTheory_not_interacts : ¬ (classicalTheory.pair 2 2).Interacts := by
  rintro ⟨Φ, t, ω, τ, hnc⟩
  apply hnc
  intro q r
  rw [classicalTheory_motion_eq_id (2 * 2) Φ t]
  rw [(classicalTheory.pair 2 2).both_prod, (classicalTheory.pair 2 2).both_prod,
    (classicalTheory.pair 2 2).both_prod]
  simp [Question.always]

end WitnessesAndContrasts

assert_pure_kernel SameStates.trans
assert_pure_kernel StateSpace.zeroFace
assert_no_sorry Measurement.Identifies.exists_zero_last
assert_pure_kernel Measurement.Identifies.exists_zero_last
assert_statement_coupled Measurement.Identifies.exists_zero_last
  [Measurement, Measurement.Identifies]
assert_pure_kernel StateSpace.Turns
assert_pure_kernel LevelTheory.RuleSAt
assert_pure_kernel LevelTheory.RuleS
assert_no_sorry classical_count
assert_pure_kernel classical_count
assert_pure_kernel classicalPair
assert_pure_kernel classicalReindex
assert_pure_kernel classicalTheory

assert_no_sorry levelTheory_questions_separate
assert_pure_kernel levelTheory_questions_separate
assert_statement_coupled levelTheory_questions_separate [LevelTheory, Question]

assert_no_sorry levelTheory_system_one_subsingleton
assert_pure_kernel levelTheory_system_one_subsingleton
assert_statement_coupled levelTheory_system_one_subsingleton [LevelTheory]

assert_no_sorry levelTheory_vectorSpan_finrank
assert_pure_kernel levelTheory_vectorSpan_finrank
assert_statement_coupled levelTheory_vectorSpan_finrank [LevelTheory, StateSpace.count]

assert_no_sorry levelTheory_isBounded
assert_pure_kernel levelTheory_isBounded
assert_statement_coupled levelTheory_isBounded [LevelTheory]

assert_no_sorry levelTheory_isCompact_of_isClosed
assert_pure_kernel levelTheory_isCompact_of_isClosed
assert_statement_coupled levelTheory_isCompact_of_isClosed [LevelTheory]

assert_no_sorry levelTheory_system2_ball
assert_pure_kernel levelTheory_system2_ball
assert_statement_coupled levelTheory_system2_ball
  [LevelTheory, LevelTheory.RuleSAt, StateSpace.Turns, SameStates, ball]

assert_no_sorry levelTheory_system2_ball_three
assert_pure_kernel levelTheory_system2_ball_three
assert_statement_coupled levelTheory_system2_ball_three
  [LevelTheory, LevelTheory.RuleSAt, ReadByParts.TurnsFirst, ReadByParts.TurnsSecond,
    ReadByParts.Interacts, SameStates, ball, MState, QubitEffect, mStateMix]

assert_no_sorry quantumTheory_ruleSAt_one
assert_pure_kernel quantumTheory_ruleSAt_one
assert_statement_coupled quantumTheory_ruleSAt_one [quantumTheory, LevelTheory.RuleSAt]

assert_no_sorry quantumTheory_isClosed
assert_pure_kernel quantumTheory_isClosed
assert_statement_coupled quantumTheory_isClosed [quantumTheory]

assert_no_sorry quantumTheory_turns
assert_pure_kernel quantumTheory_turns
assert_statement_coupled quantumTheory_turns [quantumTheory, StateSpace.Turns]

assert_no_sorry levelTheory_system2_ball_nonvacuous
assert_pure_kernel levelTheory_system2_ball_nonvacuous
assert_statement_coupled levelTheory_system2_ball_nonvacuous
  [quantumTheory, SameStates, ball]

assert_no_sorry levelTheory_system2_ball_three_nonvacuous
assert_pure_kernel levelTheory_system2_ball_three_nonvacuous
assert_statement_coupled levelTheory_system2_ball_three_nonvacuous
  [quantumTheory, SameStates, ball, MState, QubitEffect, mStateMix]

assert_no_sorry classicalTheory_ruleS
assert_pure_kernel classicalTheory_ruleS
assert_statement_coupled classicalTheory_ruleS [classicalTheory, LevelTheory.RuleS]

assert_no_sorry classicalTheory_isClosed
assert_pure_kernel classicalTheory_isClosed
assert_statement_coupled classicalTheory_isClosed [classicalTheory]

assert_no_sorry classicalTheory_motion_eq_id
assert_pure_kernel classicalTheory_motion_eq_id
assert_statement_coupled classicalTheory_motion_eq_id [classicalTheory, Motion]

assert_no_sorry classicalTheory_not_turns
assert_pure_kernel classicalTheory_not_turns
assert_statement_coupled classicalTheory_not_turns [classicalTheory, StateSpace.Turns]

assert_no_sorry classicalTheory_not_turnsFirst
assert_pure_kernel classicalTheory_not_turnsFirst
assert_statement_coupled classicalTheory_not_turnsFirst
  [classicalTheory, ReadByParts.TurnsFirst]

assert_no_sorry classicalTheory_not_turnsSecond
assert_pure_kernel classicalTheory_not_turnsSecond
assert_statement_coupled classicalTheory_not_turnsSecond
  [classicalTheory, ReadByParts.TurnsSecond]

assert_no_sorry classicalTheory_not_interacts
assert_pure_kernel classicalTheory_not_interacts
assert_statement_coupled classicalTheory_not_interacts
  [classicalTheory, ReadByParts.Interacts]

end PhysProof.ItFromBit
