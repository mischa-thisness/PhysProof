/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.ComplexLieGroups.Connectedness.Action
public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates

@[expose] public section

noncomputable section

open Complex Topology Matrix LorentzLieGroup Classical Filter NormedSpace

namespace BHW

lemma complexLorentzGroup_d0_eq_one (Λ : ComplexLorentzGroup 0) :
    Λ = 1 := by
  apply ComplexLorentzGroup.ext
  ext i j
  fin_cases i
  fin_cases j
  have hdet : Λ.val.det = (1 : ℂ) := Λ.proper
  simpa using hdet

lemma complexLorentzGroup_d0_subsingleton :
    Subsingleton (ComplexLorentzGroup 0) := by
  refine ⟨?_⟩
  intro a b
  calc
    a = 1 := complexLorentzGroup_d0_eq_one a
    _ = b := (complexLorentzGroup_d0_eq_one b).symm

end BHW
