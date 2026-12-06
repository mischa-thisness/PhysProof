import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Separability of `lp E p` over a countable index — `lp E p` is a separable (hence second-countable) space whenever the index type is countable. -/

open TopologicalSpace

namespace PhysProof

theorem lp.separableSpace_of_countable {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SeparableSpace (lp E p) := by
  classical
  let s : Set (lp E p) := ⋃ i, Set.range (lp.single p i)
  have hsep : IsSeparable s :=
    IsSeparable.iUnion fun i => isSeparable_range (lp.isometry_single i).continuous
  have hspan : IsSeparable (Submodule.span ℤ s : Set (lp E p)) := hsep.span
  have hdense : Dense (Submodule.span ℤ s : Set (lp E p)) := by
    intro f
    have hsum := lp.hasSum_single hp f
    refine mem_closure_of_tendsto hsum (Filter.Eventually.of_forall fun t => ?_)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span (Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩)
  exact hdense.isSeparable_iff.1 hspan

theorem lp.secondCountableTopology_of_countable {ι : Type*} [Countable ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SecondCountableTopology (lp E p) := by
  haveI := lp.separableSpace_of_countable (E := E) hp
  exact UniformSpace.secondCountable_of_separable (lp E p)

instance lp.instSeparableSpace {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] [hp : Fact (p ≠ ⊤)] : SeparableSpace (lp E p) :=
  lp.separableSpace_of_countable hp.out

instance lp.instSecondCountableTopology {ι : Type*} [Countable ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, SeparableSpace (E i)]
    {p : ENNReal} [Fact (1 ≤ p)] [hp : Fact (p ≠ ⊤)] : SecondCountableTopology (lp E p) :=
  lp.secondCountableTopology_of_countable hp.out

example : SeparableSpace (lp (fun _ : ℕ => ℂ) 2) :=
  lp.separableSpace_of_countable (by norm_num)

example : SeparableSpace (lp (fun _ : ℕ => ℂ) 2) :=
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  inferInstance

example : SecondCountableTopology (lp (fun _ : ℕ => ℂ) 2) :=
  lp.secondCountableTopology_of_countable (by norm_num)

example : SeparableSpace (lp (fun n : ℕ => Fin n → ℂ) 2) :=
  lp.separableSpace_of_countable (by norm_num)

assert_no_sorry lp.separableSpace_of_countable
assert_no_sorry lp.secondCountableTopology_of_countable
assert_pure_kernel lp.separableSpace_of_countable
assert_pure_kernel lp.secondCountableTopology_of_countable

end PhysProof
