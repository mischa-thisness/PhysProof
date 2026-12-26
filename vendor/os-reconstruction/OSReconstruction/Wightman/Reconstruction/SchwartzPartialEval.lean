/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import OSReconstruction.Wightman.Reconstruction.Core

@[expose] public section

noncomputable section

open SchwartzMap ContinuousLinearMap
open scoped LineDeriv

namespace OSReconstruction

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E₁] [NormedSpace ℝ E₂] in
theorem norm_x_le_norm_prod (x : E₁) (y : E₂) :
    ‖x‖ ≤ ‖(x, y)‖ :=
  le_max_left _ _

/-- Pointwise evaluation of `iteratedFDeriv` on a Schwartz difference. -/
theorem iteratedFDeriv_sub_schwartz (f g : SchwartzMap E₁ F) (n : ℕ) (x : E₁) :
    iteratedFDeriv ℝ n (⇑(f - g)) x =
      iteratedFDeriv ℝ n (⇑f) x - iteratedFDeriv ℝ n (⇑g) x := by
  have hf : ContDiff ℝ n (⇑f) := f.smooth n
  have hg : ContDiff ℝ n (⇑g) := g.smooth n
  have hfg : (⇑(f - g) : E₁ → F) = (⇑f) + fun x => -(⇑g x) := by
    ext y
    simp [sub_eq_add_neg]
  rw [hfg, iteratedFDeriv_add hf hg.neg]
  simp only [Pi.add_apply, sub_eq_add_neg]
  congr 1
  have : (fun x => -(⇑g x)) = -⇑g := rfl
  rw [this, iteratedFDeriv_neg, Pi.neg_apply]

/-- The iterated derivative of the partial evaluation `x ↦ f (x, y)` is bounded
by the corresponding iterated derivative of `f` at `(x, y)`. -/
theorem iteratedFDeriv_partialEval_eq_compContinuousLinearMap_inl
    (f : SchwartzMap (E₁ × E₂) F) (y : E₂) (l : ℕ) (x : E₁) :
    iteratedFDeriv ℝ l (fun x' => f (x', y)) x =
      (iteratedFDeriv ℝ l (⇑f) (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E₁ E₂) := by
  have htranslate : ∀ x',
      iteratedFDeriv ℝ l (fun z : E₁ × E₂ => f (z + (0, y))) (x', (0 : E₂)) =
        iteratedFDeriv ℝ l (⇑f) (x' + 0, (0 : E₂) + y) := by
    intro x'
    rw [iteratedFDeriv_comp_add_right' l (0, y)]
    simp [Prod.add_def]
  have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : E₁ × E₂ => f (z + ((0 : E₁), y))) :=
    f.smooth'.comp ((contDiff_id.add contDiff_const).of_le le_top)
  have hinl_comp := ContinuousLinearMap.iteratedFDeriv_comp_right
    (ContinuousLinearMap.inl ℝ E₁ E₂) hcomp x (by exact_mod_cast le_top (a := (l : ℕ∞)))
  have hlhs :
      (fun x' => f (x', y)) =
        (fun z : E₁ × E₂ => f (z + (0, y))) ∘ (ContinuousLinearMap.inl ℝ E₁ E₂) := by
    ext x'
    simp [ContinuousLinearMap.inl_apply]
  rw [hlhs, hinl_comp]
  exact congrArg
    (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin l => E₁ × E₂) F =>
      A.compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E₁ E₂))
    (by simpa [ContinuousLinearMap.inl_apply] using htranslate x)

/-- The iterated derivative of the partial evaluation `x ↦ f (x, y)` is bounded
by the corresponding iterated derivative of `f` at `(x, y)`. -/
theorem norm_iteratedFDeriv_partialEval_le
    (f : SchwartzMap (E₁ × E₂) F) (y : E₂) (l : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ l (fun x' => f (x', y)) x‖ ≤
      ‖iteratedFDeriv ℝ l (⇑f) (x, y)‖ := by
  rw [iteratedFDeriv_partialEval_eq_compContinuousLinearMap_inl]
  calc
    ‖(iteratedFDeriv ℝ l (⇑f) (x, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E₁ E₂)‖
      ≤ ‖iteratedFDeriv ℝ l (⇑f) (x, y)‖ *
          ∏ _ : Fin l, ‖ContinuousLinearMap.inl ℝ E₁ E₂‖ := by
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ l (⇑f) (x, y)‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro _ _
        exact ContinuousLinearMap.norm_inl_le_one ℝ E₁ E₂
    _ = ‖iteratedFDeriv ℝ l (⇑f) (x, y)‖ := by
        simp

/-- Partial evaluation of a Schwartz function in the second variable is again
a Schwartz function. -/
def SchwartzMap.partialEval₂ (f : SchwartzMap (E₁ × E₂) F) (y : E₂) :
    SchwartzMap E₁ F where
  toFun x := f (x, y)
  smooth' := f.smooth'.comp (contDiff_prodMk_left y)
  decay' k l := by
    obtain ⟨C, hC⟩ := f.decay' k l
    refine ⟨C, ?_⟩
    intro x
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun x' => f.toFun (x', y)) x‖
        ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ l f.toFun (x, y)‖ := by
            apply mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_partialEval_le f y l x)
            positivity
      _ ≤ ‖(x, y)‖ ^ k * ‖iteratedFDeriv ℝ l f.toFun (x, y)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            gcongr
            exact norm_x_le_norm_prod x y
      _ ≤ C := hC (x, y)

variable (d : ℕ)

end OSReconstruction
