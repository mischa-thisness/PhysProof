/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.ComplexLieGroups.BHWCore
public import OSReconstruction.ComplexLieGroups.JostPoints

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open Complex Topology Matrix LorentzLieGroup Classical Filter NormedSpace BHWCore

namespace BHW

variable {d n : ℕ}

def e1 (hd : 2 ≤ d) : Fin (d + 1) := ⟨1, by omega⟩
def e2 (hd : 2 ≤ d) : Fin (d + 1) := ⟨2, by omega⟩

end BHW

-- Row simplification lemmas for the spatial rotation matrix.

-- The spatial rotation preserves the Minkowski metric.

-- The spatial rotation has determinant 1.
-- Strategy: MᵀηM = η gives det²=1. Then we use a continuous path argument:
-- the family M(t) for t ∈ [0,1] where M(0)=I and M(1)=M is continuous
-- with det(M(t))² = 1, so det is constant = det(I) = 1.
-- We implement this via the matrix equation approach and the intermediate value theorem.

-- The spatial rotation as a ComplexLorentzGroup element.

-- The action of the spatial rotation on a single vector:
-- (R·v)_0 = v_0 (time fixed)
-- (R·v)_1 = c * v_1 + s * v_2  where c = a/r, s = b/r
-- (R·v)_2 = -s * v_1 + c * v_2
-- (R·v)_μ = v_μ  for μ ≥ 3

namespace BHW

end BHW
