module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Mathlib 4.37 compatibility

Written by PhysProof, not by OpenAI. Mathlib's `contDiff_apply` now speaks of dependent
functions, and `Finsupp.single_apply` compares the other way round. The copies below keep the
earlier statements under the earlier names, inside the namespace of this development.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped ContDiff

theorem contDiff_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω} {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff 𝕜 n fun f : ι → E => f i :=
  _root_.contDiff_apply 𝕜 (fun _ : ι => E) i

theorem contDiffAt_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω} {ι : Type*} [Fintype ι] (i : ι)
    (f : ι → E) : ContDiffAt 𝕜 n (fun f : ι → E => f i) f :=
  _root_.contDiffAt_apply 𝕜 (fun _ : ι => E) i f

theorem contDiffWithinAt_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω} {ι : Type*} [Fintype ι] (i : ι)
    (s : Set (ι → E)) (f : ι → E) : ContDiffWithinAt 𝕜 n (fun f : ι → E => f i) s f :=
  _root_.contDiffWithinAt_apply 𝕜 (fun _ : ι => E) i s f

theorem contDiffOn_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω} {ι : Type*} [Fintype ι] (i : ι)
    (s : Set (ι → E)) : ContDiffOn 𝕜 n (fun f : ι → E => f i) s :=
  _root_.contDiffOn_apply 𝕜 (fun _ : ι => E) i s

theorem Finsupp.single_apply {α M : Type*} [Zero M] {a a' : α} {b : M} [Decidable (a = a')] :
    Finsupp.single a b a' = if a = a' then b else 0 := by
  classical
  rw [_root_.Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

instance {m n : Type*} [Finite m] [Finite n] : IsNormableSpace ℝ (Matrix m n ℝ) :=
  isNormableSpace_of_finiteDimensional

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
