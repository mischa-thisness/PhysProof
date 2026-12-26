/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Nuclear Spaces (Pietsch characterization)

Defines the standard `NuclearSpace` typeclass (Pietsch characterization) and
proves that the Dynin-Mityagin characterization (`DyninMityaginSpace`) implies it.

## Two notions of nuclearity

The `DyninMityaginSpace` typeclass uses the **Dynin-Mityagin**
characterization: a Schauder basis with polynomial growth/decay in seminorms.
This is strictly stronger than **Pietsch nuclearity** (seminorm nuclear
dominance) because it additionally requires the existence of a Schauder basis.

The converse (Pietsch → Dynin-Mityagin) holds only for nuclear Fréchet spaces
that already possess a Schauder basis (the Dynin-Mityagin theorem). We do not
formalize that direction since our applications (Schwartz spaces) obtain the
DM structure directly from the Hermite basis.

## Main definitions and results

- `NuclearSpace` — Pietsch characterization typeclass
- `exists_CLF_le_seminorm` — Hahn-Banach for continuous seminorms
- `DyninMityaginSpace.toNuclearSpace` — DM implies Pietsch

## References

- Dynin, Mityagin, "Criterion for nuclearity in terms of approximative dimension"
- Pietsch, "Nuclear Locally Convex Spaces" (1972)
- Gel'fand-Vilenkin, "Generalized Functions" Vol. 4
-/

module

public import Nuclear.DyninMityagin
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section

namespace GaussianField

open scoped NNReal

/-! ### Nuclear Space Definition (Pietsch) -/

/-- A locally convex topological vector space over ℝ is **nuclear** if for every
    continuous seminorm `p`, there exist continuous linear functionals `(fₙ : E →L[ℝ] ℝ)`
    and non-negative reals `(cₙ)` with `Σ cₙ < ∞`, and a continuous seminorm `q ≥ p`,
    such that:

    (1) `p(x) ≤ Σₙ ‖fₙ(x)‖ · cₙ` for all `x`
    (2) `‖fₙ(x)‖ ≤ q(x)` for all `x`, `n`

    This is Pietsch's characterization, equivalent to Grothendieck's definition that
    the canonical map `E_q → E_p` between seminorm completions is nuclear. -/
class NuclearSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : Prop where
  nuclear_dominance : ∀ (p : Seminorm ℝ E), Continuous p →
    ∃ (q : Seminorm ℝ E), Continuous q ∧ (∀ x, p x ≤ q x) ∧
    ∃ (f : ℕ → (E →L[ℝ] ℝ)) (c : ℕ → ℝ),
      (∀ n, 0 ≤ c n) ∧
      Summable c ∧
      (∀ n x, ‖f n x‖ ≤ q x) ∧
      (∀ x, p x ≤ ∑' n, ‖f n x‖ * c n)

/-! ### Hahn-Banach for Continuous Seminorms -/

/-! ### Helper Lemmas for the Bridge Proof -/

/-- Auxiliary: a finset sup of seminorms applied to a sequence with polynomial
growth in each seminorm has a uniform polynomial bound.

Given `p' : ι → Seminorm ℝ E` and a finite set `s`, if each `p' i` for `i ∈ s`
satisfies `p' i (x m) ≤ Cᵢ · (1+m)^{tᵢ}`, then `(s.sup p') (x m) ≤ D · (1+m)^S`
where `S = max tᵢ` and `D = ∑ Cᵢ`. -/
lemma finset_sup_poly_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [DecidableEq ι]
    (p' : ι → Seminorm ℝ E) (s : Finset ι) (x : ℕ → E)
    (hx : ∀ i ∈ s, ∃ C > 0, ∃ t : ℕ, ∀ m, p' i (x m) ≤ C * (1 + (m : ℝ)) ^ t) :
    ∃ D > 0, ∃ S : ℕ, ∀ m, (s.sup p') (x m) ≤ D * (1 + (m : ℝ)) ^ S := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨1, one_pos, 0, fun m => by simp [Finset.sup_empty, Seminorm.bot_eq_zero]⟩
  | cons a s has ih =>
    have ih' := ih (fun i hi => hx i (Finset.mem_cons.mpr (Or.inr hi)))
    obtain ⟨D₁, hD₁, S₁, hbound₁⟩ := ih'
    obtain ⟨Ca, hCa, ta, hbounda⟩ := hx a (Finset.mem_cons.mpr (Or.inl rfl))
    refine ⟨Ca + D₁, by linarith, max ta S₁, fun m => ?_⟩
    rw [Finset.sup_cons]
    have h1m : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    have h1m_le : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith
    have hpow_le_left : (1 + (m : ℝ)) ^ ta ≤ (1 + (m : ℝ)) ^ (max ta S₁) :=
      pow_le_pow_right₀ h1m_le (le_max_left ta S₁)
    have hpow_le_right : (1 + (m : ℝ)) ^ S₁ ≤ (1 + (m : ℝ)) ^ (max ta S₁) :=
      pow_le_pow_right₀ h1m_le (le_max_right ta S₁)
    have hle_sup_left : (p' a) (x m) ≤ (Ca + D₁) * (1 + (m : ℝ)) ^ (max ta S₁) := by
      calc (p' a) (x m) ≤ Ca * (1 + (m : ℝ)) ^ ta := hbounda m
        _ ≤ Ca * (1 + (m : ℝ)) ^ (max ta S₁) :=
            mul_le_mul_of_nonneg_left hpow_le_left (le_of_lt hCa)
        _ ≤ (Ca + D₁) * (1 + (m : ℝ)) ^ (max ta S₁) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt h1m) _)
    have hle_sup_right : (s.sup p') (x m) ≤ (Ca + D₁) * (1 + (m : ℝ)) ^ (max ta S₁) := by
      calc (s.sup p') (x m) ≤ D₁ * (1 + (m : ℝ)) ^ S₁ := hbound₁ m
        _ ≤ D₁ * (1 + (m : ℝ)) ^ (max ta S₁) :=
            mul_le_mul_of_nonneg_left hpow_le_right (le_of_lt hD₁)
        _ ≤ (Ca + D₁) * (1 + (m : ℝ)) ^ (max ta S₁) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt h1m) _)
    exact sup_le hle_sup_left hle_sup_right

/-! ### Strong Convergence of Schauder Expansion -/

/-! ### Bridge: Dynin-Mityagin → Pietsch -/

end GaussianField
