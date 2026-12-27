import PhysProof.Foundations.Awareness.Core
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! State-derived benchmarks — A benchmark built from a state, an observable, a model and a noise bound. If the model depends only on the reading, equal readings give equal benchmarks; in a toy example another observable differs. -/

namespace PhysProof.Awareness.StateBenchmark

open PhysProof.Awareness

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure MeasuredSystem where
  state        : Type
  fin          : Fintype state
  obs          : state → ℝ
  pred         : state → ℝ
  noise        : ℝ
  noise_nonneg : 0 ≤ noise

def Passes (e : BenchmarkExperiment) : Prop :=
  |e.predicted - e.measured| ≤ e.errorBound

def Separates {σ : Type} (o : σ → ℝ) (s s' : σ) : Prop :=
  o s ≠ o s'

namespace MeasuredSystem

variable (M : MeasuredSystem)

def benchmarkAt (s : M.state) : BenchmarkExperiment :=
  { predicted := M.pred s, measured := M.obs s, errorBound := M.noise }

def IsBenchmarkOf (e : BenchmarkExperiment) : Prop :=
  ∃ s : M.state, e = M.benchmarkAt s

def withObs (o : M.state → ℝ) : MeasuredSystem :=
  { state := M.state, fin := M.fin, obs := o, pred := M.pred,
    noise := M.noise, noise_nonneg := M.noise_nonneg }

def ModelFactorsThroughObs : Prop :=
  ∃ g : ℝ → ℝ, ∀ s : M.state, M.pred s = g (M.obs s)

theorem benchmarkAt_isBenchmarkOf (s : M.state) : M.IsBenchmarkOf (M.benchmarkAt s) :=
  ⟨s, rfl⟩

theorem isBenchmarkOf_passes_iff (s : M.state) :
    Passes (M.benchmarkAt s) ↔ |M.pred s - M.obs s| ≤ M.noise :=
  Iff.rfl

theorem isBenchmarkOf_passes_iff_exists (e : BenchmarkExperiment) (h : M.IsBenchmarkOf e) :
    Passes e ↔ ∃ s : M.state, e = M.benchmarkAt s ∧ |M.pred s - M.obs s| ≤ M.noise := by
  constructor
  · intro hp
    obtain ⟨s, hs⟩ := h
    refine ⟨s, hs, ?_⟩
    rw [hs] at hp
    exact hp
  · intro hex
    obtain ⟨s, hs, hb⟩ := hex
    rw [hs]
    exact hb

theorem isBenchmarkOf_errorBound_nonneg (e : BenchmarkExperiment) (h : M.IsBenchmarkOf e) :
    0 ≤ e.errorBound := by
  obtain ⟨s, hs⟩ := h
  rw [hs]
  exact M.noise_nonneg

theorem single_channel_measured_eq (s s' : M.state) (h : M.obs s = M.obs s') :
    (M.benchmarkAt s).measured = (M.benchmarkAt s').measured :=
  h

theorem single_channel_cannot_separate (s s' : M.state) (h : M.obs s = M.obs s')
    (hg : M.ModelFactorsThroughObs) :
    M.benchmarkAt s = M.benchmarkAt s' := by
  obtain ⟨g, hg⟩ := hg
  show (⟨M.pred s, M.obs s, M.noise⟩ : BenchmarkExperiment) = ⟨M.pred s', M.obs s', M.noise⟩
  rw [hg s, hg s', h]

theorem single_channel_same_verdict (s s' : M.state) (h : M.obs s = M.obs s')
    (hg : M.ModelFactorsThroughObs) :
    Passes (M.benchmarkAt s) ↔ Passes (M.benchmarkAt s') := by
  rw [M.single_channel_cannot_separate s s' h hg]

theorem single_channel_readout_cannot_separate (s s' : M.state) (h : M.obs s = M.obs s')
    (d : ℝ → Prop) :
    d (M.benchmarkAt s).measured ↔ d (M.benchmarkAt s').measured := by
  show d (M.obs s) ↔ d (M.obs s')
  rw [h]

theorem ne_of_benchmark_ne (s s' : M.state) (hne : M.benchmarkAt s ≠ M.benchmarkAt s') :
    s ≠ s' := by
  intro h
  subst h
  exact hne rfl

end MeasuredSystem

def exampleSystem : MeasuredSystem :=
  { state := Bool, fin := inferInstance, obs := fun _ => 0, pred := fun _ => 0,
    noise := 1, noise_nonneg := zero_le_one }

def exampleObs₂ (b : Bool) : ℝ :=
  cond b 1 0

theorem example_channel_one_identifies :
    exampleSystem.benchmarkAt true = exampleSystem.benchmarkAt false :=
  rfl

theorem example_channel_two_separates :
    (exampleSystem.withObs exampleObs₂).benchmarkAt true ≠
      (exampleSystem.withObs exampleObs₂).benchmarkAt false := by
  intro h
  have h2 := congrArg BenchmarkExperiment.measured h
  change (1 : ℝ) = 0 at h2
  exact one_ne_zero h2

theorem other_channel_can_separate_example :
    ∃ (M : MeasuredSystem) (o₂ : M.state → ℝ) (s s' : M.state),
      M.obs s = M.obs s' ∧
      M.benchmarkAt s = M.benchmarkAt s' ∧
      Separates o₂ s s' ∧
      (M.withObs o₂).benchmarkAt s ≠ (M.withObs o₂).benchmarkAt s' := by
  refine ⟨exampleSystem, exampleObs₂, true, false, rfl, rfl, ?_, example_channel_two_separates⟩
  intro h
  change (1 : ℝ) = 0 at h
  exact one_ne_zero h

assert_no_sorry MeasuredSystem.single_channel_cannot_separate
assert_no_sorry other_channel_can_separate_example
assert_no_sorry MeasuredSystem.isBenchmarkOf_passes_iff_exists
assert_pure_kernel MeasuredSystem.single_channel_cannot_separate
assert_pure_kernel other_channel_can_separate_example
assert_pure_kernel MeasuredSystem.isBenchmarkOf_passes_iff_exists

end PhysProof.Awareness.StateBenchmark
