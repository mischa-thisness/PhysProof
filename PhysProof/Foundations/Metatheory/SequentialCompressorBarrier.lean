import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Sequential Compressor Barrier — Every computable strictly positive rational sequential binary predictor incurs linear KL redundancy on some computable deterministic source; says nothing about finite-corpus language models. -/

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

theorem no_computable_universal_sublinear_compressor :
    ∀ q : CompRatSeqMeasure,
      (∀ w, 0 < q.prob w) →
      ∃ μ : CompRatSeqMeasure,
        (∀ n, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
        ∀ n : ℕ, (n : ℝ) ≤ seqKLBits μ q n := by
  sorry

theorem uniform_coin_predictor_example :
    ∃ q : CompRatSeqMeasure,
      (∀ w : List Bool, q.num w = 1 ∧ q.den w = 2 ^ w.length) ∧
      (∀ w : List Bool, 0 < q.prob w) ∧
      ∃ μ : CompRatSeqMeasure,
        (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
        ∀ n : ℕ, seqKLBits μ q n = (n : ℝ) := by
  sorry

theorem fixed_deterministic_source_bounded_kl_control :
    ∃ μ : CompRatSeqMeasure,
      (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) ∧
      ∃ q : CompRatSeqMeasure,
        (∀ w : List Bool, 0 < q.prob w) ∧
        ∀ n : ℕ, seqKLBits μ q n < 1 := by
  sorry

theorem nonpositive_predictor_degenerate_kl_control :
    ∃ q : CompRatSeqMeasure,
      (¬ ∀ w : List Bool, 0 < q.prob w) ∧
      ∀ μ : CompRatSeqMeasure,
        (∀ n : ℕ, ∃ w : List.Vector Bool n, μ.prob w.1 = 1) →
        ∀ n : ℕ, seqKLBits μ q n = 0 := by
  sorry

end PhysProof.Metatheory.SequentialCompressorBarrier
