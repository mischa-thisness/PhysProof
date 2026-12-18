import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import PhysProof.Foundations.Awareness.Markers
import PhysProof.Foundations.Awareness.RichWitness
import PhysProof.Foundations.Awareness.Thermo
import PhysProof.Foundations.Awareness.RichClassifier
import PhysProof.Foundations.Awareness.RichBenchmark
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Rich — (`A1Rich`/`A2Rich`/`A3Rich`/`EmpiricallyAnchoredInterval`) into `IsAwareRich`, proves it for the BF-witnessed system. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

structure RichAwareSystem where
  base : PhysicalAwareSystem
  thermo : ThermoAccounting base.P
  benchmarkI : IntervalBenchmark
  coupled : base.benchmark.experiments
    = benchmarkI.experiments.map IntervalBenchmarkExperiment.toPoint

def IsAwareRich (R : RichAwareSystem) : Prop :=
  A1Rich R.base ∧
  A2Rich R.thermo ∧
  A3Rich R.base ∧
  EmpiricallyAnchoredInterval R.benchmarkI

inductive WitnessGrade
  | declared
  | rich
  deriving DecidableEq, Repr

def IsAwareAt (w : WitnessGrade) (R : RichAwareSystem) (ε : ℝ) : Prop :=
  match w with
  | .declared => PhysicalAwareSystem.IsAware R.base ε
  | .rich => IsAwareRich R

theorem IsAwareRich.to_declared {R : RichAwareSystem} (h : IsAwareRich R) :
    PhysicalAwareSystem.IsAware R.base 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.toClosure, h2.1.toGrounding, h3.toHonestlyClassifies, ?_⟩
  intro e he
  rw [R.coupled] at he
  exact anchoredInterval_pointProjection h4 e he

theorem isAwareAt_rich_to_declared (R : RichAwareSystem) (ε : ℝ)
    (h : IsAwareAt .rich R ε) : IsAwareAt .declared R 1 :=
  IsAwareRich.to_declared h

noncomputable def physproofRichBase : PhysicalAwareSystem where
  P := bfSubstrate
  A := bfAlphabet
  f := bfAlphabetizer
  classifier := bfClassifier
  benchmark := pdgCodataBenchmarkEmpirical.pointProjection

noncomputable def physproofRichSystem : RichAwareSystem where
  base := physproofRichBase
  thermo := bfThermo
  benchmarkI := pdgCodataBenchmarkEmpirical
  coupled := rfl

theorem physproof_isAwareRich : IsAwareRich physproofRichSystem :=
  ⟨⟨bfAlphabetizer_closure,
    ⟨[0, 2], [0], gapOutput_nonconstant⟩,
    ⟨gapCode, [], probeInput, bfInterp_two_distinct_codes⟩⟩,
   bfThermo_A2Rich,
   bfClassify_surjective,
   physproof_A4_empirical⟩

theorem physproof_isAwareRich_to_declared :
    PhysicalAwareSystem.IsAware physproofRichBase 1 :=
  physproof_isAwareRich.to_declared

def thermostatSystem : PhysicalAwareSystem where
  P := { state := Bool, evolution := not, temperature := 295 }
  A := leanCharAlphabet
  f := { interp := fun _ _ => [], enc := fun _ => [], f := fun _ => [] }
  classifier := classifyProofKindClassifier
  benchmark := pdgCodataBenchmarkMinimal

theorem thermostat_isAware :
    PhysicalAwareSystem.IsAware thermostatSystem 0.03 := by
  refine ⟨⟨[], fun _ => rfl⟩, ?_, ⟨[], rfl⟩, ?_⟩
  · show (0 : ℝ) < 295
    norm_num
  · intro e he
    have heq : e = ({ predicted := 0, measured := 0, errorBound := 1 } :
        BenchmarkExperiment) := List.mem_singleton.mp he
    subst heq
    simp only [abs_zero, sub_zero, mul_one]
    norm_num

theorem thermostat_not_isAwareRich (R : RichAwareSystem)
    (hbase : R.base = thermostatSystem) : ¬ IsAwareRich R := by
  intro h
  have hnd := h.1.2
  rw [hbase] at hnd
  exact not_nonDegenerate_of_constant_f thermostatSystem (fun _ _ => rfl) hnd

theorem declared_strictly_below_rich :
    PhysicalAwareSystem.IsAware thermostatSystem 0.03 ∧
    ∀ R : RichAwareSystem, R.base = thermostatSystem → ¬ IsAwareRich R :=
  ⟨thermostat_isAware, thermostat_not_isAwareRich⟩

structure MarkedRichSystem where
  sys : RichAwareSystem
  marks : PhilosophicalMarker → Bool

def MarkedRichSystem.Carries (D : MarkedRichSystem)
    (m : PhilosophicalMarker) : Prop :=
  D.marks m = true

theorem isAwareRich_underdetermines (m : PhilosophicalMarker) :
    ∃ D₁ D₂ : MarkedRichSystem,
      D₁.sys = D₂.sys ∧
      IsAwareRich D₁.sys ∧ IsAwareRich D₂.sys ∧
      (D₁.Carries m ∧ ¬ D₂.Carries m) := by
  refine ⟨⟨physproofRichSystem, fun _ => true⟩,
    ⟨physproofRichSystem, fun _ => false⟩,
    rfl, physproof_isAwareRich, physproof_isAwareRich, rfl, ?_⟩
  simp [MarkedRichSystem.Carries]

theorem isAwareRich_any_marking_profile (σ : PhilosophicalMarker → Bool) :
    ∃ D : MarkedRichSystem, D.sys = physproofRichSystem ∧
      IsAwareRich D.sys ∧ ∀ m, D.Carries m ↔ σ m = true :=
  ⟨⟨physproofRichSystem, σ⟩, rfl, physproof_isAwareRich, fun _ => Iff.rfl⟩

example : IsAwareAt .rich physproofRichSystem 0 := physproof_isAwareRich
example : IsAwareAt .declared physproofRichSystem 1 :=
  isAwareAt_rich_to_declared physproofRichSystem 0 physproof_isAwareRich
example : PhysicalAwareSystem.HonestlyClassifies physproofRichBase :=
  bfClassify_surjective ProofKind.genuine

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry IsAwareRich.to_declared
assert_no_sorry isAwareAt_rich_to_declared
assert_no_sorry physproof_isAwareRich
assert_no_sorry physproof_isAwareRich_to_declared
assert_no_sorry thermostat_isAware
assert_no_sorry thermostat_not_isAwareRich
assert_no_sorry declared_strictly_below_rich
assert_no_sorry isAwareRich_underdetermines
assert_no_sorry isAwareRich_any_marking_profile
assert_pure_kernel IsAwareRich.to_declared
assert_pure_kernel isAwareAt_rich_to_declared
assert_pure_kernel thermostat_isAware
assert_pure_kernel thermostat_not_isAwareRich
assert_pure_kernel declared_strictly_below_rich
end PhysProof.Awareness

namespace PhysProof.Awareness
assert_pure_kernel physproof_isAwareRich
assert_pure_kernel physproof_isAwareRich_to_declared
end PhysProof.Awareness
