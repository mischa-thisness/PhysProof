/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.SCV.SchwartzComplete
public import OSReconstruction.SCV.DistributionalUniqueness
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import OSReconstruction.SchwartzSeminormCompat

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace SCV

/-- The real- and complex-scalar Schwartz seminorm families agree on
complex-valued Schwartz maps, hence so do their finite suprema.  Keeping this
at the finite-family level avoids repeating scalar-conversion inductions at
every continuous Schwartz-map transport. -/
theorem finsetSup_schwartzSeminormFamily_real_eq_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    (s : Finset (Nat × Nat))
    (phi : SchwartzMap E Complex) :
    (s.sup (schwartzSeminormFamily Real E Complex)) phi =
      (s.sup (schwartzSeminormFamily Complex E Complex)) phi := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_eq :
          (schwartzSeminormFamily Real E Complex a) phi =
            (schwartzSeminormFamily Complex E Complex a) phi := by
        simp only [SchwartzMap.schwartzSeminormFamily_apply', SchwartzMap.seminorm_eq_real]
      simp [Finset.sup_insert, ih, ha_eq]

end SCV

namespace OSReconstruction

end OSReconstruction
