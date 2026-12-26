/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceHigherDerivatives

@[expose] public section

noncomputable section

open scoped Topology FourierTransform LineDeriv
open Set MeasureTheory

attribute [local instance 101] secondCountableTopologyEither_of_left

namespace OSReconstruction

/-- Multiplying a smooth rapidly decaying function on the support of the
multiplier derivatives by a temperate multiplier gives a Schwartz function. -/
noncomputable def schwartzMap_of_temperate_mul_rapid_on_derivSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ F : E → ℂ)
    (S : Set E)
    (hχ_temperate : Function.HasTemperateGrowth χ)
    (hχ_deriv_support :
      ∀ r : ℕ, ∀ x : E,
        iteratedFDeriv ℝ r χ x ≠ 0 → x ∈ S)
    (hF_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (hF_rapid_on_S :
      ∀ r s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ S, (1 + ‖x‖) ^ s * ‖iteratedFDeriv ℝ r F x‖ ≤ C) :
    SchwartzMap E ℂ where
  toFun := fun x => χ x * F x
  smooth' := hχ_temperate.1.mul hF_smooth
  decay' := by
    intro k n
    rcases hχ_temperate.norm_iteratedFDeriv_le_uniform n with
      ⟨kχ, Cχ, hCχ_nonneg, hCχ_bound⟩
    choose CF hCF_nonneg hCF_bound using fun i : ℕ =>
      hF_rapid_on_S (n - i) (k + kχ)
    let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cχ * CF i
    refine ⟨C, ?_⟩
    intro x
    have hn_top : (n : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))
    have hLeib := norm_iteratedFDeriv_mul_le (n := n) hχ_temperate.1 hF_smooth x
      hn_top
    have hone_pos : 0 ≤ 1 + ‖x‖ := by positivity
    have hxpow_le : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by
      exact pow_le_pow_left₀ (norm_nonneg x) (by linarith [norm_nonneg x]) k
    have hterm : ∀ i ∈ Finset.range (n + 1),
        ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
          ‖iteratedFDeriv ℝ (n - i) F x‖) ≤
          (n.choose i : ℝ) * Cχ * CF i := by
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (by simpa using hi)
      have hchoose_nonneg : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      have hF_norm_nonneg : 0 ≤ ‖iteratedFDeriv ℝ (n - i) F x‖ := norm_nonneg _
      have hχ_bound := hCχ_bound i hi_le x
      by_cases hχ_zero : iteratedFDeriv ℝ i χ x = 0
      · have hleft_zero :
            ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
              ‖iteratedFDeriv ℝ (n - i) F x‖) = 0 := by
          simp [hχ_zero]
        rw [hleft_zero]
        exact mul_nonneg (mul_nonneg hchoose_nonneg hCχ_nonneg) (hCF_nonneg i)
      · have hxS : x ∈ S := hχ_deriv_support i x hχ_zero
        have hF_bound := hCF_bound i x hxS
        have hpoly_mul :
            ‖x‖ ^ k * (1 + ‖x‖) ^ kχ ≤ (1 + ‖x‖) ^ (k + kχ) := by
          calc
            ‖x‖ ^ k * (1 + ‖x‖) ^ kχ ≤
                (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ kχ := by
                  exact mul_le_mul_of_nonneg_right hxpow_le (pow_nonneg hone_pos kχ)
            _ = (1 + ‖x‖) ^ (k + kχ) := by
                  rw [← pow_add]
        have hcore :
            ‖x‖ ^ k * ‖iteratedFDeriv ℝ i χ x‖ *
              ‖iteratedFDeriv ℝ (n - i) F x‖ ≤ Cχ * CF i := by
          calc
            ‖x‖ ^ k * ‖iteratedFDeriv ℝ i χ x‖ *
                ‖iteratedFDeriv ℝ (n - i) F x‖
                ≤ ‖x‖ ^ k * (Cχ * (1 + ‖x‖) ^ kχ) *
                    ‖iteratedFDeriv ℝ (n - i) F x‖ := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hχ_bound (pow_nonneg (norm_nonneg x) k))
                    hF_norm_nonneg
            _ = Cχ * (‖x‖ ^ k * (1 + ‖x‖) ^ kχ *
                    ‖iteratedFDeriv ℝ (n - i) F x‖) := by ring
            _ ≤ Cχ * ((1 + ‖x‖) ^ (k + kχ) *
                    ‖iteratedFDeriv ℝ (n - i) F x‖) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hpoly_mul hF_norm_nonneg)
                    hCχ_nonneg
            _ ≤ Cχ * CF i := by
                  exact mul_le_mul_of_nonneg_left hF_bound hCχ_nonneg
        calc
          ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
            ‖iteratedFDeriv ℝ (n - i) F x‖)
              = (n.choose i : ℝ) *
                  (‖x‖ ^ k * ‖iteratedFDeriv ℝ i χ x‖ *
                    ‖iteratedFDeriv ℝ (n - i) F x‖) := by ring
          _ ≤ (n.choose i : ℝ) * (Cχ * CF i) := by
                exact mul_le_mul_of_nonneg_left hcore hchoose_nonneg
          _ = (n.choose i : ℝ) * Cχ * CF i := by ring
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => χ y * F y) x‖
          ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
                ‖iteratedFDeriv ℝ (n - i) F x‖ := by
            exact mul_le_mul_of_nonneg_left hLeib (pow_nonneg (norm_nonneg x) k)
      _ = ∑ i ∈ Finset.range (n + 1),
              ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
                ‖iteratedFDeriv ℝ (n - i) F x‖) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cχ * CF i := by
            exact Finset.sum_le_sum hterm
      _ = C := by rfl

end OSReconstruction
