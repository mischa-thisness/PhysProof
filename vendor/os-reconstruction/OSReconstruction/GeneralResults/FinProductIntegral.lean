/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2026 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

noncomputable section

open MeasureTheory MeasurableSpace

variable {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The measurable equivalence `(Fin (n + m) → α) ≃ᵐ (Fin n → α) × (Fin m → α)`.
    Combines `finSumFinEquiv` reindexing with the sum-pi splitting. -/
noncomputable def MeasurableEquiv.finAddProd (n m : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin (n + m) → α) ≃ᵐ (Fin n → α) × (Fin m → α) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => α) finSumFinEquiv).symm |>.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => α))

/-- The `finAddProd` equivalence preserves volume (Lebesgue measure). -/
theorem MeasureTheory.volume_preserving_finAddProd (n m : ℕ) (α : Type*)
    [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (MeasurableEquiv.finAddProd n m α) volume volume := by
  unfold MeasurableEquiv.finAddProd
  exact MeasurePreserving.trans
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (n + m) => α) finSumFinEquiv).symm)
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => α))

/-- **Bridge: the `finAddProd` inverse equals `Fin.append` componentwise.**

This converts the abstract measure-theoretic equiv used by `finAddProd` into
the concrete `Fin.append` that appears in QFT-side statements like the
cluster integrand `F (Fin.append x y)`. -/
theorem MeasurableEquiv.finAddProd_symm_apply
    {α : Type*} [MeasurableSpace α] (n m : ℕ)
    (x : Fin n → α) (y : Fin m → α) :
    (MeasurableEquiv.finAddProd n m α).symm (x, y) = Fin.append x y := by
  -- `finAddProd = A.trans B` with `A = (piCongrLeft _ finSumFinEquiv).symm`
  -- and `B = sumPiEquivProdPi _`, so `finAddProd.symm (x, y) = A.symm (B.symm (x, y))`
  -- and on indices via finSumFinEquiv this matches Fin.append componentwise.
  have hBsymm :
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => α)).symm (x, y) =
        fun (s : Fin n ⊕ Fin m) => Sum.rec (motive := fun _ => α) x y s := by
    rfl
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · -- k = Fin.castAdd m i.  LHS: use piCongrLeft_apply_apply with e = finSumFinEquiv
    --                              and a = inl i, so (e a) = finSumFinEquiv (inl i)
    --                              = Fin.castAdd m i.
    have : (MeasurableEquiv.finAddProd n m α).symm (x, y) (Fin.castAdd m i) = x i := by
      change ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => α) finSumFinEquiv)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => α)).symm (x, y)))
          (Fin.castAdd m i) = x i
      rw [MeasurableEquiv.coe_piCongrLeft, hBsymm]
      have hcast : Fin.castAdd m i = finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m) := by
        simp [finSumFinEquiv_apply_left]
      rw [hcast, Equiv.piCongrLeft_apply_apply]
    simpa [Fin.append_left] using this
  · -- k = Fin.natAdd n j.
    have : (MeasurableEquiv.finAddProd n m α).symm (x, y) (Fin.natAdd n j) = y j := by
      change ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => α) finSumFinEquiv)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => α)).symm (x, y)))
          (Fin.natAdd n j) = y j
      rw [MeasurableEquiv.coe_piCongrLeft, hBsymm]
      have hnat : Fin.natAdd n j = finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin m) := by
        simp [finSumFinEquiv_apply_right]
      rw [hnat, Equiv.piCongrLeft_apply_apply]
    simpa [Fin.append_right] using this

end
