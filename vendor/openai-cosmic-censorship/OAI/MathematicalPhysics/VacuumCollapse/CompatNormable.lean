module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Instances.Matrix

/-!
# Mathlib 4.37 compatibility: matrices over a normed space are normable

Written by PhysProof, not by OpenAI. Mathlib's rules for derivatives of compositions now ask for
`IsNormableSpace`, which matrices lack because their norm is only a local instance.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

instance instIsNormableSpaceMatrix {m n E : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] : IsNormableSpace ℝ (Matrix m n E) :=
  inferInstanceAs (IsNormableSpace ℝ (m → n → E))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
