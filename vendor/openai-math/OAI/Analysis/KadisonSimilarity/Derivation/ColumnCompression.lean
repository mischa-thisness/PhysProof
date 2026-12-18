module

public import OAI.Analysis.KadisonSimilarity.Derivation.CyclicApproximation

@[expose] public section

namespace OAI

/-! Contractive extraction of one column of a C-star matrix. -/
noncomputable section
namespace KadisonSimilarity

variable {A : Type*}

/-- Extract a column without changing the number of rows. -/
def cstarColumn {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) A) (j : Fin n) :
    CStarMatrix (Fin n) (Fin 1) A :=
  CStarMatrix.ofMatrix (fun i _ => X i j)

@[simp] theorem cstarColumn_apply {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) A)
    (j i : Fin n) (k : Fin 1) : cstarColumn X j i k = X i j := rfl

variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

open scoped WithCStarModule in
/-- A coordinate projection on the standard C-star module is contractive. -/
theorem norm_cstarColumn_le {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) A) (j : Fin n) :
    ‖cstarColumn X j‖ ≤ ‖X‖ := by
  classical
  let C : NNReal := ⟨‖X‖, norm_nonneg X⟩
  change ‖cstarColumn X j‖ ≤ (C : ℝ)
  refine CStarMatrix.norm_le_of_forall_inner_le fun v w => ?_
  have he : CStarMatrix.toCLM (cstarColumn X j) v =
      (WithCStarModule.equiv A (Fin 1 → A)).symm (Pi.single (0 : Fin 1) (CStarMatrix.toCLM X v j)) := by
    apply (WithCStarModule.equiv A (Fin 1 → A)).injective
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    change (CStarMatrix.toCLM (cstarColumn X j) v) 0 = (CStarMatrix.toCLM X v) j
    simp only [CStarMatrix.toCLM_apply_eq_sum, cstarColumn_apply,
      WithCStarModule.equiv_symm_pi_apply]
  calc ‖inner A w (CStarMatrix.toCLM (cstarColumn X j) v)‖
      ≤ ‖w‖ * ‖CStarMatrix.toCLM (cstarColumn X j) v‖ := by
        simpa [mul_comm] using CStarModule.norm_inner_le (WithCStarModule A (Fin 1 → A))
    _ = ‖w‖ * ‖CStarMatrix.toCLM X v j‖ := by rw [he, WithCStarModule.norm_single]
    _ ≤ ‖w‖ * (‖CStarMatrix.toCLM X‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          ((WithCStarModule.norm_apply_le_norm _ j).trans (X.toCLM.le_opNorm v)) (norm_nonneg w)
    _ = (C : ℝ) * ‖v‖ * ‖w‖ := by
        change _ = ‖CStarMatrix.toCLM X‖ * ‖v‖ * ‖w‖
        ring

end KadisonSimilarity

end

end OAI
