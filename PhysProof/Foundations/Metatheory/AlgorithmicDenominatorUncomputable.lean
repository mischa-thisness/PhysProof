import PhysProof.Foundations.AlgorithmicInfo.CanonicalKPlain
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic

/-! Plain Kolmogorov Complexity Barriers — Under Mathlib's fixed program numbering, K_plain has no computable constant-factor lower estimate and finite halting probes leave fixed-length table K_plain unbounded; KT is computable. -/

namespace PhysProof.Metatheory.AlgorithmicDenominatorUncomputable

open PhysProof.AlgorithmicInfo PhysProof.KolmogorovUncomputable
open Nat.Partrec (Code)

def encodesTable (c : Code) (M tbl : ℕ) : Prop :=
  ∃ ys : List ℕ,
    ys.length = M ∧
    (∀ (i : ℕ) (hi : i < ys.length), ys[i] ∈ c.eval i) ∧
    tbl = Encodable.encode ys

theorem kPlain_no_computable_factor_approx
    (αNum αDen : ℕ) (hαNum : 0 < αNum) (hαDen : 0 < αDen) :
    ¬ ∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((αNum : ℝ) / (αDen : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ) := by
  sorry

theorem finite_probe_kPlain_table_unbounded
    (S : Finset ℕ) (c₀ : Code) (h₀ : ∀ n ∈ S, (c₀.eval n).Dom) :
    ∃ M : ℕ,
      (∀ n ∈ S, n < M) ∧
      ∀ B : ℕ,
        ∃ (c₁ : Code) (tbl : ℕ),
          (∀ n ∈ S, c₁.eval n = c₀.eval n) ∧
          (∀ n < M, (c₁.eval n).Dom) ∧
          encodesTable c₁ M tbl ∧
          B < K_plain tbl := by
  sorry

theorem kPlain_examples_and_controls :
    ((¬ ∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (2 : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ)) ∧
    (∃ (estNum estDen : ℕ → ℕ),
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (1 : ℝ)) * ((K_plain x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((K_plain x + 1 : ℕ) : ℝ))) ∧
    (∃ (estNum estDen : ℕ → ℕ),
      Computable estNum ∧ Computable estDen ∧
      ∀ x : ℕ,
        0 < estDen x ∧
        ((1 : ℝ) / (1 : ℝ)) * ((KT x + 1 : ℕ) : ℝ) ≤
          (estNum x : ℝ) / (estDen x : ℝ) ∧
        (estNum x : ℝ) / (estDen x : ℝ) ≤ ((KT x + 1 : ℕ) : ℝ)) ∧
    (let S : Finset ℕ := {0, 1, 2};
      (∀ n ∈ S, (Code.succ.eval n).Dom) ∧
      encodesTable Code.succ 3 (Encodable.encode ([1, 2, 3] : List ℕ)) ∧
      (∀ n ∈ S, n < 4) ∧
      ∃ (c₁ : Code) (tbl : ℕ),
        (∀ n ∈ S, c₁.eval n = Code.succ.eval n) ∧
        (∀ n < 4, (c₁.eval n).Dom) ∧
        encodesTable c₁ 4 tbl ∧
        10 < K_plain tbl) ∧
    (∃ c_div : Code,
      ¬ (c_div.eval 0).Dom ∧
      ¬ ∃ (M : ℕ) (c₁ : Code),
        (0 < M ∧ c₁.eval 0 = c_div.eval 0) ∧
        (∀ n < M, (c₁.eval n).Dom)) := by
  sorry

end PhysProof.Metatheory.AlgorithmicDenominatorUncomputable
