/- Modified for PhysProof, 2026-12-26, from https://github.com/mrdouglasny/gaussian-field commit e28a381288f0:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/-
Copyright (c) 2026 Michael R. Douglas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Nuclear Representation of CLMs from Nuclear Spaces

For any continuous linear map T : E → H from a nuclear Fréchet space to
a Hilbert space, produces a nuclear representation:

  T(f) = ∑_m φ_m(f) · y_m,  ∑_m ‖y_m‖ < ∞

where φ_m are equicontinuous coefficient functionals (bounded by one
seminorm) and y_m ∈ H.

## Proof technique

1. Schauder expansion: ⟨w, T(f)⟩ = ∑_m c_m(f) ⟨w, T(ψ_m)⟩
2. Polynomial growth of ‖T(ψ_m)‖ (from continuity of T)
3. Define y_m = (1+m)^{-s} T(ψ_m), φ_m = (1+m)^s c_m
4. Choose s = p+2 so ∑ ‖y_m‖ ≤ C ∑ (1+m)^{-2} < ∞

## References

- Gel'fand, Vilenkin, "Generalized Functions" Vol 4, Ch 3-4
-/

module

public import Nuclear.DyninMityagin
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section

namespace GaussianField

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [DyninMityaginSpace E]

/-! ## P-series summability helper -/

/-- Sum of (1+m)^(-2) converges (p-series test). -/
lemma summable_one_add_rpow_neg_two :
    Summable (fun m : ℕ => (1 + (m : ℝ)) ^ ((-2) : ℝ)) := by
  have h := (summable_nat_add_iff (f := fun n => (↑n : ℝ) ^ ((-2) : ℝ)) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num : ((-2) : ℝ) < -1))
  simp only [Nat.cast_add, Nat.cast_one] at h
  -- v4.33: `convert` emits an AddCommMonoid instance goal that ext cannot discharge
  exact h.congr fun m => by rw [add_comm]

/-! ## Finset sup of polynomial bounds -/

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [DyninMityaginSpace E] in
/-- The sup of finitely many polynomially-bounded seminorms is polynomially bounded. -/
lemma finset_sup_seminorm_poly_bound
    {ι' : Type*} (p' : ι' → Seminorm ℝ E)
    (s : Finset ι')
    (x : ℕ → E)
    (hx : ∀ i : ι', ∃ C > 0, ∃ (t : ℕ),
      ∀ m : ℕ, p' i (x m) ≤ C * (1 + (m : ℝ)) ^ t) :
    ∃ (C₁ : ℝ) (p₁ : ℕ), 0 < C₁ ∧
      ∀ m : ℕ, (s.sup p') (x m) ≤ C₁ * (1 + (m : ℝ)) ^ p₁ := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨1, 0, one_pos, fun m => ?_⟩
    simp only [Finset.sup_empty, Seminorm.bot_eq_zero, zero_apply]
    positivity
  | cons a s' ha ih =>
    obtain ⟨C_prev, p_prev, hC_prev, h_prev⟩ := ih
    obtain ⟨C_a, hC_a, t_a, h_a⟩ := hx a
    refine ⟨C_prev + C_a, max p_prev t_a, add_pos hC_prev hC_a, fun m => ?_⟩
    rw [Finset.sup_cons]
    have hone_le : (1 : ℝ) ≤ 1 + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg' m)
    calc (p' a ⊔ s'.sup p') (x m)
        = p' a (x m) ⊔ (s'.sup p') (x m) :=
          Seminorm.sup_apply _ _ _
      _ ≤ p' a (x m) + (s'.sup p') (x m) := by
          exact max_le (le_add_of_nonneg_right
            (apply_nonneg _ _)) (le_add_of_nonneg_left
            (apply_nonneg _ _))
      _ ≤ C_a * (1 + ↑m) ^ t_a + C_prev * (1 + ↑m) ^ p_prev :=
          add_le_add (h_a m) (h_prev m)
      _ ≤ C_a * (1 + ↑m) ^ max p_prev t_a +
          C_prev * (1 + ↑m) ^ max p_prev t_a := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hone_le (le_max_right _ _))
              (le_of_lt hC_a)
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hone_le (le_max_left _ _))
              (le_of_lt hC_prev)
      _ = (C_prev + C_a) * (1 + ↑m) ^ max p_prev t_a := by ring

/-! ## Polynomial growth of CLM images on basis -/

/-- CLM images of basis elements grow polynomially in the index. -/
theorem clm_image_growth
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →L[ℝ] H) :
    ∃ (C : ℝ) (p₁ : ℕ), 0 < C ∧
      ∀ m : ℕ, ‖T (DyninMityaginSpace.basis m)‖ ≤ C * (1 + (m : ℝ)) ^ p₁ := by
  have hcont : Continuous ((normSeminorm ℝ H).comp T.toLinearMap) := by
    exact T.continuous.norm
  obtain ⟨s, C₀, hC₀_ne, hle⟩ :=
    Seminorm.bound_of_continuous DyninMityaginSpace.h_with _ hcont
  have hfinset_bound : ∃ (C₁ : ℝ) (p₁ : ℕ), 0 < C₁ ∧
      ∀ m : ℕ, (s.sup DyninMityaginSpace.p) (DyninMityaginSpace.basis m) ≤
        C₁ * (1 + (m : ℝ)) ^ p₁ :=
    finset_sup_seminorm_poly_bound DyninMityaginSpace.p s DyninMityaginSpace.basis
      DyninMityaginSpace.basis_growth
  obtain ⟨C₁, p₁, hC₁_pos, hfinset⟩ := hfinset_bound
  have hC₀_pos : (0 : ℝ) < C₀ := by positivity
  exact ⟨C₀ * C₁, p₁, mul_pos hC₀_pos hC₁_pos, fun m =>
    calc ‖T (DyninMityaginSpace.basis m)‖
        ≤ C₀ * (s.sup DyninMityaginSpace.p) (DyninMityaginSpace.basis m) := by
          have := hle (DyninMityaginSpace.basis m)
          simp only [Seminorm.comp_apply, coe_normSeminorm, smul_apply,
                     NNReal.smul_def, smul_eq_mul] at this
          exact this
      _ ≤ C₀ * (C₁ * (1 + (m : ℝ)) ^ p₁) :=
          mul_le_mul_of_nonneg_left (hfinset m) (le_of_lt hC₀_pos)
      _ = C₀ * C₁ * (1 + (m : ℝ)) ^ p₁ := by ring⟩

/-! ## Nuclear representation theorem -/

end GaussianField
