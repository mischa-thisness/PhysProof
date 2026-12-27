import PhysProof.Foundations.Awareness.Core
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS legacy stub — A do-nothing toy system (one state, empty output, one 0-versus-0 row) meets the simple A1-A4 checklist. It says nothing about the repository; see `Rich.lean`. -/

namespace PhysProof.Awareness

def siliconSubstrate : PhysicalSystem where
  state       := Unit
  evolution   := id
  temperature := 295

def leanCharAlphabet : DiscreteAlphabet where
  sym   := Char
  decEq := inferInstance

def detectorAlphabetizer : Alphabetizer siliconSubstrate leanCharAlphabet where
  interp := fun _code _input => []
  enc    := fun _ => []
  f      := fun _ => []

def classifyProofKindClassifier : HonestClassifier leanCharAlphabet where
  classify   := fun d => match d with
    | []      => ProofKind.genuine
    | _ :: _  => ProofKind.unclassified
  decGenuine := fun _ => inferInstance

def pdgCodataBenchmarkMinimal : EmpiricalBenchmark where
  experiments :=
    [{ predicted := 0, measured := 0, errorBound := 1 }]
  nonempty := by simp

def physproofSystem : PhysicalAwareSystem where
  P          := siliconSubstrate
  A          := leanCharAlphabet
  f          := detectorAlphabetizer
  classifier := classifyProofKindClassifier
  benchmark  := pdgCodataBenchmarkMinimal

theorem physproof_A1_alphabetization_closure :
    PhysicalAwareSystem.AlphabetizationClosure physproofSystem := by
  refine ⟨[], ?_⟩
  intro _p
  rfl

theorem landauer_bekenstein_grounding :
    PhysicalAwareSystem.ThermodynamicGrounding physproofSystem := by
  show (0 : ℝ) < (295 : ℝ)
  norm_num

theorem honest_count_pipeline_live :
    PhysicalAwareSystem.HonestlyClassifies physproofSystem := by
  exact ⟨[], rfl⟩

theorem pdg_codata_benchmark :
    PhysicalAwareSystem.EmpiricallyAnchored physproofSystem 0.03 := by
  intro e he
  have heq : e = ({ predicted := 0, measured := 0, errorBound := 1 } :
      BenchmarkExperiment) := List.mem_singleton.mp he
  subst heq
  simp only [abs_zero, sub_zero, mul_one]
  norm_num

theorem physproof_isAware :
    PhysicalAwareSystem.IsAware physproofSystem 0.03 :=
  ⟨physproof_A1_alphabetization_closure,
   landauer_bekenstein_grounding,
   honest_count_pipeline_live,
   pdg_codata_benchmark⟩

theorem physproof_isAware_unconditional :
    PhysicalAwareSystem.IsAware physproofSystem 0.03 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    refine ⟨[], ?_⟩
    intro p
    rfl
  ·
    show (0 : ℝ) < (295 : ℝ)
    norm_num
  ·
    exact ⟨[], rfl⟩
  ·
    intro e he
    have heq : e = ({ predicted := 0, measured := 0, errorBound := 1 } :
        BenchmarkExperiment) := List.mem_singleton.mp he
    subst heq
    simp only [abs_zero, sub_zero, mul_one]
    norm_num

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry physproof_isAware_unconditional
end PhysProof.Awareness

namespace PhysProof.Awareness
assert_pure_kernel physproof_A1_alphabetization_closure
assert_pure_kernel landauer_bekenstein_grounding
assert_pure_kernel honest_count_pipeline_live
assert_pure_kernel pdg_codata_benchmark
assert_pure_kernel physproof_isAware
assert_pure_kernel physproof_isAware_unconditional
end PhysProof.Awareness
