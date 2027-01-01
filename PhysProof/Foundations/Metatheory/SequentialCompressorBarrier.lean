import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Sequential Predictor Barrier — Every strictly positive computable rational additive binary measure incurs at least n bits of KL redundancy on some computable deterministic source; excludes irrational or semimeasure rules. -/

namespace PhysProof.Metatheory.SequentialCompressorBarrier

open scoped BigOperators

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure CompRatSeqMeasure where
  num : List Bool → ℕ
  den : List Bool → ℕ
  comp_num : Computable num
  comp_den : Computable den
  den_pos  : ∀ w, 0 < den w
  prob_nil : num [] = den []
  prob_add : ∀ w,
    (num (w ++ [false]) * den (w ++ [true]) + num (w ++ [true]) * den (w ++ [false])) * den w =
      num w * den (w ++ [false]) * den (w ++ [true])

noncomputable def CompRatSeqMeasure.prob (μ : CompRatSeqMeasure) (w : List Bool) : ℝ :=
  (μ.num w : ℝ) / (μ.den w : ℝ)

noncomputable def seqKLBits (μ q : CompRatSeqMeasure) (n : ℕ) : ℝ :=
  ∑ w : List.Vector Bool n,
    if μ.prob w.1 = 0 then 0 else μ.prob w.1 * Real.logb 2 (μ.prob w.1 / q.prob w.1)

private theorem prob_nil_eq_one (μ : CompRatSeqMeasure) : μ.prob [] = 1 := by
  unfold CompRatSeqMeasure.prob
  rw [μ.prob_nil]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (μ.den_pos [])))

private theorem prob_add_eq (μ : CompRatSeqMeasure) (w : List Bool) :
    μ.prob (w ++ [false]) + μ.prob (w ++ [true]) = μ.prob w := by
  unfold CompRatSeqMeasure.prob
  have h0 : (μ.den (w ++ [false]) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (μ.den_pos (w ++ [false])))
  have h1 : (μ.den (w ++ [true]) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (μ.den_pos (w ++ [true])))
  have hw : (μ.den w : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (μ.den_pos w))
  rw [div_add_div _ _ h0 h1, div_eq_div_iff (mul_ne_zero h0 h1) hw,
    mul_comm (μ.den (w ++ [false]) : ℝ) (μ.num (w ++ [true]) : ℝ), ← mul_assoc]
  exact_mod_cast μ.prob_add w

private theorem prob_le_iff_cross_mul (μ : CompRatSeqMeasure) (u v : List Bool) :
    μ.prob u ≤ μ.prob v ↔ μ.num u * μ.den v ≤ μ.num v * μ.den u := by
  unfold CompRatSeqMeasure.prob
  have hu : (0 : ℝ) < (μ.den u : ℝ) := Nat.cast_pos.mpr (μ.den_pos u)
  have hv : (0 : ℝ) < (μ.den v : ℝ) := Nat.cast_pos.mpr (μ.den_pos v)
  rw [div_le_div_iff₀ hu hv]
  norm_cast

private theorem chain_length (f : ℕ → List Bool) (hf_zero : f 0 = [])
    (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b]) :
    ∀ n, (f n).length = n := by
  intro n
  induction n with
  | zero => simp [hf_zero]
  | succ n ih =>
    rcases hf_step n with ⟨b, hb⟩
    simp [hb, ih]

private def detMeasure (f : ℕ → List Bool) (hf_comp : Computable f)
    (hf_zero : f 0 = []) (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b]) :
    CompRatSeqMeasure where
  num := fun w => if w = f w.length then 1 else 0
  den := fun _ => 1
  comp_num := by
    have hdec : Computable (fun w : List Bool => decide (w = f w.length)) :=
      ((Primrec.eq (α := List Bool)).decide.to_comp).comp
        Computable.id (hf_comp.comp Computable.list_length)
    exact (Computable.cond hdec (Computable.const 1) (Computable.const 0)).of_eq fun w => by
      split_ifs with h
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_false h]; rfl
  comp_den := Computable.const 1
  den_pos := fun _ => Nat.one_pos
  prob_nil := by simp [hf_zero]
  prob_add := fun w => by
    simp only [mul_one, List.length_append, List.length_singleton]
    rcases hf_step w.length with ⟨b₀, hb₀⟩
    have hlen : (f w.length).length = w.length := chain_length f hf_zero hf_step w.length
    by_cases hw : w = f w.length
    · have hff : w ++ [false] = f (w.length + 1) ↔ false = b₀ := by
        rw [hb₀, ← hw]
        simp
      have htt : w ++ [true] = f (w.length + 1) ↔ true = b₀ := by
        rw [hb₀, ← hw]
        simp
      cases b₀
      · have h1 : w ++ [false] = f (w.length + 1) := hff.mpr rfl
        have h2 : w ++ [true] ≠ f (w.length + 1) := fun h => Bool.noConfusion (htt.mp h)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · have h1 : w ++ [false] ≠ f (w.length + 1) := fun h => Bool.noConfusion (hff.mp h)
        have h2 : w ++ [true] = f (w.length + 1) := htt.mpr rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · have hne : ∀ b : Bool, w ++ [b] ≠ f (w.length + 1) := by
        intro b hEq
        rw [hb₀] at hEq
        exact hw (List.append_inj_left hEq hlen.symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
        ite_eq_right_of_eq_false _ _ (eq_false (hne false)),
        ite_eq_right_of_eq_false _ _ (eq_false (hne true))]

private theorem detMeasure_prob_self (f : ℕ → List Bool) (hf_comp : Computable f)
    (hf_zero : f 0 = []) (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b]) (n : ℕ) :
    (detMeasure f hf_comp hf_zero hf_step).prob (f n) = 1 := by
  unfold CompRatSeqMeasure.prob detMeasure
  have hlen := chain_length f hf_zero hf_step n
  simp [hlen]

private theorem detMeasure_prob_ne (f : ℕ → List Bool) (hf_comp : Computable f)
    (hf_zero : f 0 = []) (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b])
    (w : List Bool) (hw : w ≠ f w.length) :
    (detMeasure f hf_comp hf_zero hf_step).prob w = 0 := by
  unfold CompRatSeqMeasure.prob detMeasure
  simp [hw]

private theorem detMeasure_has_one (f : ℕ → List Bool) (hf_comp : Computable f)
    (hf_zero : f 0 = []) (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b]) (n : ℕ) :
    ∃ w : List.Vector Bool n, (detMeasure f hf_comp hf_zero hf_step).prob w.val = 1 :=
  ⟨⟨f n, chain_length f hf_zero hf_step n⟩, detMeasure_prob_self f hf_comp hf_zero hf_step n⟩

private theorem detMeasure_sum_eq (f : ℕ → List Bool) (hf_comp : Computable f)
    (hf_zero : f 0 = []) (hf_step : ∀ n, ∃ b : Bool, f (n + 1) = f n ++ [b])
    (n : ℕ) (F : List Bool → ℝ) :
    (∑ w : List.Vector Bool n,
      if (detMeasure f hf_comp hf_zero hf_step).prob w.val = 0 then 0 else F w.val) = F (f n) := by
  let w₀ : List.Vector Bool n := ⟨f n, chain_length f hf_zero hf_step n⟩
  rw [Finset.sum_eq_single w₀]
  · have h1 : (detMeasure f hf_comp hf_zero hf_step).prob w₀.val = 1 :=
      detMeasure_prob_self f hf_comp hf_zero hf_step n
    simp [w₀, h1]
  · intro w _ hne
    have hne_val : w.val ≠ f w.val.length := by
      intro heq
      apply hne
      apply Subtype.ext
      rw [heq, w.property]
    have h0 := detMeasure_prob_ne f hf_comp hf_zero hf_step w.val hne_val
    simp [h0]
  · intro hnot
    exact absurd (Finset.mem_univ w₀) hnot

private def advStep (q : CompRatSeqMeasure) (w : List Bool) : List Bool :=
  if q.num (w ++ [false]) * q.den (w ++ [true]) ≤
      q.num (w ++ [true]) * q.den (w ++ [false])
  then w ++ [false]
  else w ++ [true]

private def adv (q : CompRatSeqMeasure) : ℕ → List Bool
  | 0 => []
  | n + 1 => advStep q (adv q n)

private theorem computable_advStep (q : CompRatSeqMeasure) : Computable (advStep q) := by
  have hw0 : Computable (fun w : List Bool => w ++ [false]) :=
    Computable.list_concat.comp Computable.id (Computable.const false)
  have hw1 : Computable (fun w : List Bool => w ++ [true]) :=
    Computable.list_concat.comp Computable.id (Computable.const true)
  have hlhs : Computable (fun w : List Bool => q.num (w ++ [false]) * q.den (w ++ [true])) :=
    Primrec.nat_mul.to_comp.comp (q.comp_num.comp hw0) (q.comp_den.comp hw1)
  have hrhs : Computable (fun w : List Bool => q.num (w ++ [true]) * q.den (w ++ [false])) :=
    Primrec.nat_mul.to_comp.comp (q.comp_num.comp hw1) (q.comp_den.comp hw0)
  have hdec : Computable (fun w : List Bool =>
      decide (q.num (w ++ [false]) * q.den (w ++ [true]) ≤
        q.num (w ++ [true]) * q.den (w ++ [false]))) :=
    Primrec.nat_le.decide.to_comp.comp hlhs hrhs
  exact (Computable.cond hdec hw0 hw1).of_eq fun w => by
    dsimp [advStep]
    split_ifs with h <;> simp [h]

private theorem computable_adv (q : CompRatSeqMeasure) : Computable (adv q) := by
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => List Bool) [] (fun _ ih => advStep q ih) n) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (((computable_advStep q).comp (Computable.snd.comp Computable.snd)).to₂)
  exact hrec.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [adv, ih]

private theorem adv_step_exists (q : CompRatSeqMeasure) (n : ℕ) :
    ∃ b : Bool, adv q (n + 1) = adv q n ++ [b] := by
  dsimp [adv, advStep]
  split_ifs
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem prob_adv_mul_le (q : CompRatSeqMeasure) (n : ℕ) :
    (2 : ℝ) ^ n * q.prob (adv q n) ≤ 1 := by
  induction n with
  | zero =>
    simp [adv, prob_nil_eq_one]
  | succ n ih =>
    have hsum : q.prob (adv q n ++ [false]) + q.prob (adv q n ++ [true]) = q.prob (adv q n) :=
      prob_add_eq q (adv q n)
    have hhalf : 2 * q.prob (adv q (n + 1)) ≤ q.prob (adv q n) := by
      dsimp [adv, advStep]
      split_ifs with h
      · have hle : q.prob (adv q n ++ [false]) ≤ q.prob (adv q n ++ [true]) :=
          (prob_le_iff_cross_mul q _ _).mpr h
        linarith
      · have hle : q.prob (adv q n ++ [true]) ≤ q.prob (adv q n ++ [false]) :=
          (prob_le_iff_cross_mul q _ _).mpr (Nat.le_of_not_ge h)
        linarith
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    calc
      (2 : ℝ) ^ (n + 1) * q.prob (adv q (n + 1))
          = (2 : ℝ) ^ n * (2 * q.prob (adv q (n + 1))) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ n * q.prob (adv q n) := mul_le_mul_of_nonneg_left hhalf hpow
      _ ≤ 1 := ih

theorem no_computable_universal_sublinear_compressor :
    ∀ q : CompRatSeqMeasure,
      (∀ w, 0 < q.prob w) →
      ∃ μ : CompRatSeqMeasure,
        (∀ n, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
        ∀ n : ℕ, (n : ℝ) ≤ seqKLBits μ q n := by
  intro q hq
  let μ := detMeasure (adv q) (computable_adv q) rfl (adv_step_exists q)
  refine ⟨μ, detMeasure_has_one (adv q) (computable_adv q) rfl (adv_step_exists q), ?_⟩
  intro n
  unfold seqKLBits
  rw [detMeasure_sum_eq (adv q) (computable_adv q) rfl (adv_step_exists q) n
    (fun l => μ.prob l * Real.logb 2 (μ.prob l / q.prob l))]
  rw [detMeasure_prob_self (adv q) (computable_adv q) rfl (adv_step_exists q) n, one_mul]
  have hqn : 0 < q.prob (adv q n) := hq (adv q n)
  have hratio : (2 : ℝ) ^ n ≤ 1 / q.prob (adv q n) :=
    (le_div_iff₀ hqn).mpr (prob_adv_mul_le q n)
  have hlog : Real.logb 2 ((2 : ℝ) ^ n) ≤ Real.logb 2 (1 / q.prob (adv q n)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hratio
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  exact hlog

private theorem primrec_pow_two : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', ih]

private theorem primrec_replicate_bool (b : Bool) : Primrec (fun n : ℕ => List.replicate n b) :=
  (Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]

private def detConst (b : Bool) : CompRatSeqMeasure :=
  detMeasure (fun n => List.replicate n b) (primrec_replicate_bool b).to_comp rfl
    (fun _ => ⟨b, List.replicate_succ'⟩)

private theorem detConst_sum_eq (b : Bool) (n : ℕ) (F : List Bool → ℝ) :
    (∑ w : List.Vector Bool n,
      if (detConst b).prob w.val = 0 then 0 else F w.val) = F (List.replicate n b) :=
  detMeasure_sum_eq (fun k => List.replicate k b) (primrec_replicate_bool b).to_comp rfl
    (fun _ => ⟨b, List.replicate_succ'⟩) n F

private def fairCoin : CompRatSeqMeasure where
  num := fun _ => 1
  den := fun w => 2 ^ w.length
  comp_num := Computable.const 1
  comp_den := (primrec_pow_two.comp Primrec.list_length).to_comp
  den_pos := fun w => pow_pos (by decide) w.length
  prob_nil := rfl
  prob_add := fun w => by
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

private def mixFalseMeasure : CompRatSeqMeasure where
  num := fun w => if w = List.replicate w.length false then 3 * 2 ^ w.length + 1 else 1
  den := fun w => 4 * 2 ^ w.length
  comp_num := by
    have hp : PrimrecPred (fun w : List Bool => w = List.replicate w.length false) :=
      Primrec.eq.comp Primrec.id ((primrec_replicate_bool false).comp Primrec.list_length)
    have ht : Primrec (fun w : List Bool => 3 * 2 ^ w.length + 1) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 3) (primrec_pow_two.comp Primrec.list_length))
        (Primrec.const 1)
    exact (Primrec.ite hp ht (Primrec.const 1)).to_comp
  comp_den :=
    (Primrec.nat_mul.comp (Primrec.const 4) (primrec_pow_two.comp Primrec.list_length)).to_comp
  den_pos := fun w => mul_pos (by decide) (pow_pos (by decide) w.length)
  prob_nil := by decide
  prob_add := fun w => by
    simp only [List.length_append, List.length_singleton]
    have htrue : w ++ [true] ≠ List.replicate (w.length + 1) false := by
      intro hEq
      have hmem : true ∈ List.replicate (w.length + 1) false := hEq ▸ (by simp)
      simp at hmem
    have hfalse : w ++ [false] = List.replicate (w.length + 1) false ↔
        w = List.replicate w.length false := by
      simp [List.replicate_succ']
    by_cases hw : w = List.replicate w.length false
    · have hf : w ++ [false] = List.replicate (w.length + 1) false := hfalse.mpr hw
      rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true hf),
        ite_eq_right_of_eq_false _ _ (eq_false htrue)]
      simp only [pow_succ]
      ring
    · have hf : w ++ [false] ≠ List.replicate (w.length + 1) false := mt hfalse.mp hw
      rw [ite_eq_right_of_eq_false _ _ (eq_false hw), ite_eq_right_of_eq_false _ _ (eq_false hf),
        ite_eq_right_of_eq_false _ _ (eq_false htrue)]
      simp only [pow_succ]
      ring

theorem sequential_compressor_example_and_controls :
    (∃ q : CompRatSeqMeasure,
      (∀ w : List Bool, q.num w = 1 ∧ q.den w = 2 ^ w.length) ∧
      (∀ w : List Bool, 0 < q.prob w) ∧
      ∃ μ : CompRatSeqMeasure,
        (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
        ∀ n : ℕ, seqKLBits μ q n = (n : ℝ)) ∧
    (∃ μ : CompRatSeqMeasure,
      (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
      ∃ q : CompRatSeqMeasure,
        (∀ w : List Bool, 0 < q.prob w) ∧
        ∀ n : ℕ, seqKLBits μ q n < 1) ∧
    (∃ q : CompRatSeqMeasure,
      (¬ ∀ w : List Bool, 0 < q.prob w) ∧
      ∃ μ : CompRatSeqMeasure,
        (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
        ∃ (n : ℕ) (w : List.Vector Bool n), μ.prob w.1 = 1 ∧ q.prob w.1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fairCoin, fun _ => ⟨rfl, rfl⟩, fun w => ?_, detConst false, ?_, ?_⟩
    · unfold CompRatSeqMeasure.prob fairCoin
      positivity
    · exact detMeasure_has_one (fun n => List.replicate n false)
        (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩)
    · intro n
      unfold seqKLBits
      rw [detConst_sum_eq false n
        (fun l => (detConst false).prob l *
          Real.logb 2 ((detConst false).prob l / fairCoin.prob l))]
      rw [show (detConst false).prob (List.replicate n false) = 1 from
        detMeasure_prob_self (fun k => List.replicate k false)
          (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩) n]
      rw [one_mul]
      have hfp : fairCoin.prob (List.replicate n false) = 1 / (2 : ℝ) ^ n := by
        unfold CompRatSeqMeasure.prob fairCoin
        simp
      rw [hfp, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  · refine ⟨detConst false, ?_, mixFalseMeasure, fun w => ?_, ?_⟩
    · exact detMeasure_has_one (fun n => List.replicate n false)
        (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩)
    · unfold CompRatSeqMeasure.prob mixFalseMeasure
      have hnum : (0 : ℕ) <
          (if w = List.replicate w.length false then 3 * 2 ^ w.length + 1 else 1) := by
        split_ifs <;> omega
      exact div_pos (Nat.cast_pos.mpr hnum)
        (Nat.cast_pos.mpr (mul_pos (by decide) (pow_pos (by decide) w.length)))
    · intro n
      unfold seqKLBits
      rw [detConst_sum_eq false n
        (fun l => (detConst false).prob l *
          Real.logb 2 ((detConst false).prob l / mixFalseMeasure.prob l))]
      rw [show (detConst false).prob (List.replicate n false) = 1 from
        detMeasure_prob_self (fun k => List.replicate k false)
          (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩) n]
      rw [one_mul]
      have hmp : mixFalseMeasure.prob (List.replicate n false) =
          (3 * (2 : ℝ) ^ n + 1) / (4 * (2 : ℝ) ^ n) := by
        unfold CompRatSeqMeasure.prob mixFalseMeasure
        simp
      have hpos : (0 : ℝ) < mixFalseMeasure.prob (List.replicate n false) := by
        rw [hmp]
        positivity
      have hgt : (1 : ℝ) / 2 < mixFalseMeasure.prob (List.replicate n false) := by
        rw [hmp]
        have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        linarith
      have hlt2 : 1 / mixFalseMeasure.prob (List.replicate n false) < 2 := by
        rw [div_lt_iff₀ hpos]
        linarith
      have hlog : Real.logb 2 (1 / mixFalseMeasure.prob (List.replicate n false)) < Real.logb 2 2 :=
        Real.logb_lt_logb (by norm_num) (by positivity) hlt2
      rw [Real.logb_self_eq_one (by norm_num)] at hlog
      exact hlog
  · refine ⟨detConst true, ?_, detConst false, ?_, 1, ⟨[false], rfl⟩, ?_, ?_⟩
    · intro hpos
      have h0 : (detConst true).prob [false] = 0 := by
        apply detMeasure_prob_ne (fun k => List.replicate k true)
          (primrec_replicate_bool true).to_comp rfl (fun k => ⟨true, List.replicate_succ'⟩)
        decide
      have hlt := hpos [false]
      linarith
    · exact detMeasure_has_one (fun n => List.replicate n false)
        (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩)
    · exact detMeasure_prob_self (fun k => List.replicate k false)
        (primrec_replicate_bool false).to_comp rfl (fun _ => ⟨false, List.replicate_succ'⟩) 1
    · exact detMeasure_prob_ne (fun k => List.replicate k true)
        (primrec_replicate_bool true).to_comp rfl (fun _ => ⟨true, List.replicate_succ'⟩)
        [false] (by decide)

assert_no_sorry no_computable_universal_sublinear_compressor
assert_pure_kernel no_computable_universal_sublinear_compressor
assert_statement_coupled no_computable_universal_sublinear_compressor
  [CompRatSeqMeasure, CompRatSeqMeasure.prob, seqKLBits]

assert_no_sorry sequential_compressor_example_and_controls
assert_pure_kernel sequential_compressor_example_and_controls
assert_statement_coupled sequential_compressor_example_and_controls
  [CompRatSeqMeasure, CompRatSeqMeasure.prob, seqKLBits]

end PhysProof.Metatheory.SequentialCompressorBarrier
