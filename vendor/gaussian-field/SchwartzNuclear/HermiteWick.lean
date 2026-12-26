/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Hermite Polynomials and Wick Ordering

The Wick-ordered monomial `:x^n:_c` (defined by the recursion
`:x^0: = 1`, `:x^1: = x`, `:x^{n+2}: = x · :x^{n+1}: - (n+1)·c · :x^n:`)
equals the scaled probabilist's Hermite polynomial:

  `:x^n:_c = c^{n/2} · He_n(x / √c)`

This file proves this identity by induction using the Hermite three-term
recurrence from `HermiteFunctions.lean`.

## Main results

- `scaledHermite_succ_succ` — the scaled Hermite polynomial satisfies the
  Wick monomial recursion
- `wick_eq_hermiteR` — the Wick monomial equals the scaled Hermite polynomial
  (using `√c ^ n` form)
- `wick_eq_hermiteR_rpow` — same, using `c ^ (n/2)` form

## References

- Simon, *The P(φ)₂ Euclidean QFT*, §I.3
- Glimm-Jaffe, *Quantum Physics*, §8.6
-/

module

public import SchwartzNuclear.HermiteFunctions
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

open Polynomial Real

/-! ## Wick monomial recursion -/

/-- The Wick-ordered monomial `:x^n:_c` defined by the three-term recursion.
This is a general definition — not specific to any QFT project. -/
def wickMonomial : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, x => x
  | n + 2, c, x => x * wickMonomial (n + 1) c x - (n + 1 : ℝ) * c * wickMonomial n c x

@[simp] theorem wickMonomial_zero (c x : ℝ) : wickMonomial 0 c x = 1 := rfl
@[simp] theorem wickMonomial_one (c x : ℝ) : wickMonomial 1 c x = x := rfl

/-! ## Scaled Hermite polynomial satisfies Wick recursion -/

/-- The scaled Hermite polynomial `(√c)^n · He_n(x/√c)`. -/
def scaledHermite (n : ℕ) (c x : ℝ) : ℝ :=
  Real.sqrt c ^ n * (hermiteR n).eval (x / Real.sqrt c)

@[simp] theorem scaledHermite_zero (c x : ℝ) : scaledHermite 0 c x = 1 := by
  simp [scaledHermite, hermiteR, hermite_zero]

/-! ## Main theorem: Wick monomial = scaled Hermite polynomial -/

/-! ## Multiplication-by-x identity (rearranged Wick recursion) -/

/-! ## Homogeneity

`:γ·x^n:_{γ²·c} = γ^n · :x^n:_c`. Proved by induction using the
three-term recurrence — pure algebra, no Hermite-functional content. -/

/-! ## Bivariate Wick addition (binomial-type formula)

The Wick monomial in a sum `(c₁ + c₂, x + y)` expands as a binomial-type
sum. This is the polynomial identity equivalent to the generating-function
factorisation
  `exp(t(x+y) − (c₁+c₂)t²/2)
     = exp(tx − c₁ t²/2) · exp(ty − c₂ t²/2)`
expanded coefficient-wise in `t`. -/

/-! ### Choose-absorption identities (real-valued versions). -/

/-! ### Three-term recursion for `bivariateSum`. -/

/-! ## Multivariate Wick multinomial expansion

The multivariate generalisation of the bivariate addition formula.
For any finite index set `ι`, and any `γ ξ : ι → ℝ`,

  `wickMonomial k (∑_j γ_j²) (∑_j γ_j · ξ_j)
     = ∑_{|α|=k} (k! / ∏_j α_j!) · (∏_j γ_j^{α_j}) · ∏_j wickMonomial α_j 1 ξ_j`.

Proof by `Finset.induction_on s` on the support set `s : Finset ι`,
using `wickMonomial_add_add` to peel off one summand at a time and
`wickMonomial_homogeneity` to absorb the resulting `γ_j^k` factors.
-/

end
