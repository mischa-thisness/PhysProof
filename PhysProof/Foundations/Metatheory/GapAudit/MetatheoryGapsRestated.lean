import PhysProof.Foundations.Metatheory.TaoICM
import PhysProof.Foundations.Metatheory.TegmarkIPAM
import PhysProof.Foundations.Metatheory.CompressionIntelligence
import PhysProof.Foundations.Metatheory.GlobalWorkspace
import PhysProof.Foundations.InformationThermodynamics.GaiaSimulation
import PhysProof.Foundations.Metatheory.PvsNPCompiled

/-! Metatheory gaps restated — non-vacuous restatements of the empty metatheory gaps that the project's definitions can express -/

namespace PhysProof.GapAudit.Restated

def optimal_compressor_unrealizable_restated : Prop :=
  ∃ p : PhysProof.InformationTheory.FinDist (Fin 2),
    ∀ ℓ : Fin 2 → ℕ, PhysProof.InformationTheory.kraftAdmissible ℓ →
      PhysProof.InformationTheory.Hb p < PhysProof.InformationTheory.L p ℓ

def a1_selfmodel_regress_unpriced_open_restated : Prop :=
  1 < PhysProof.InformationThermodynamics.selfModelCompression

theorem a1_selfmodel_regress_unpriced_open_restated_false :
    ¬ a1_selfmodel_regress_unpriced_open_restated := by
  unfold a1_selfmodel_regress_unpriced_open_restated
  first
    | (unfold PhysProof.InformationThermodynamics.selfModelCompression; exact lt_irrefl _)
    | simp [PhysProof.InformationThermodynamics.selfModelCompression]
    | norm_num [PhysProof.InformationThermodynamics.selfModelCompression]

def physical_np_hardness_open_restated : Prop :=
  ∀ M : PhysProof.Metatheory.PvsNPCompiled.PhysicalModel,
    ∀ L, PhysProof.Complexity.InNP L → M.solvesPoly L → PhysProof.Complexity.InP L

theorem physical_np_hardness_open_restated_iff :
    physical_np_hardness_open_restated ↔
      ∀ L, PhysProof.Complexity.InNP L → PhysProof.Complexity.InP L := by
  constructor
  · intro h L hL
    exact h ⟨fun _ => True, fun _ _ => trivial⟩ L hL trivial
  · intro h M L hL _
    exact h L hL

end PhysProof.GapAudit.Restated
