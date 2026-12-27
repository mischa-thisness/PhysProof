import PhysProof.Foundations.Metatheory.TaoICM
import PhysProof.Foundations.Metatheory.TegmarkIPAM
import PhysProof.Foundations.Metatheory.CompressionIntelligence
import PhysProof.Foundations.Metatheory.GlobalWorkspace
import PhysProof.Foundations.InformationThermodynamics.GaiaSimulation
import PhysProof.Foundations.Metatheory.PvsNPCompiled

/-! Metatheory gaps, attempted restatements — A two-symbol source that no integer code fits exactly; the physical NP-hardness attempt collapses to P = NP, so the physical question remains unformalized. -/

namespace PhysProof.GapAudit.Restated

def exists_source_integer_code_above_entropy : Prop :=
  ∃ p : PhysProof.InformationTheory.FinDist (Fin 2),
    ∀ ℓ : Fin 2 → ℕ, PhysProof.InformationTheory.kraftAdmissible ℓ →
      PhysProof.InformationTheory.Hb p < PhysProof.InformationTheory.L p ℓ

def np_solved_by_any_model_in_p : Prop :=
  ∀ M : PhysProof.Metatheory.PvsNPCompiled.PhysicalModel,
    ∀ L, PhysProof.Complexity.InNP L → M.solvesPoly L → PhysProof.Complexity.InP L

theorem np_solved_by_any_model_in_p_iff_np_subset_p :
    np_solved_by_any_model_in_p ↔
      ∀ L, PhysProof.Complexity.InNP L → PhysProof.Complexity.InP L := by
  constructor
  · intro h L hL
    exact h ⟨fun _ => True, fun _ _ => trivial⟩ L hL trivial
  · intro h M L hL _
    exact h L hL

end PhysProof.GapAudit.Restated
