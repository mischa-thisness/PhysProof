import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.A4Invariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · A1–A4 are mutually independent (irredundant) — Backs the paper's unargued "why exactly four" with four concrete countermodels. -/

set_option linter.style.longLine false

namespace PhysProof.Awareness

open PhysicalAwareSystem

def baseP : PhysicalSystem where
  state       := Unit
  evolution   := id
  temperature := 295

def baseA : DiscreteAlphabet where
  sym   := Char
  decEq := inferInstance

def goodAlph : Alphabetizer baseP baseA where
  interp := fun _ _ => []
  enc    := fun _ => []
  f      := fun _ => []

def goodClf : HonestClassifier baseA where
  classify   := fun d => match d with
    | []     => ProofKind.genuine
    | _ :: _ => ProofKind.unclassified
  decGenuine := fun _ => inferInstance

def goodBench : EmpiricalBenchmark where
  experiments := [{ predicted := 0, measured := 0, errorBound := 1 }]
  nonempty    := by simp

def badAlph : Alphabetizer baseP baseA where
  interp := fun _ _ => []
  enc    := fun _ => []
  f      := fun _ => ['a']

def failA1System : PhysicalAwareSystem where
  P          := baseP
  A          := baseA
  f          := badAlph
  classifier := goodClf
  benchmark  := goodBench

theorem A1_independent :
    ∃ S : PhysicalAwareSystem,
      (ThermodynamicGrounding S ∧ HonestlyClassifies S ∧ EmpiricallyAnchored S 0.03) ∧
      ¬ AlphabetizationClosure S := by
  refine ⟨failA1System, ⟨?_, ?_, ?_⟩, ?_⟩
  ·
    change (0 : ℝ) < 295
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
  ·
    rintro ⟨code, h⟩
    exact absurd (h ()) (by simp [failA1System, badAlph])

def badP : PhysicalSystem where
  state       := Unit
  evolution   := id
  temperature := -1

def goodAlphBadP : Alphabetizer badP baseA where
  interp := fun _ _ => []
  enc    := fun _ => []
  f      := fun _ => []

def failA2System : PhysicalAwareSystem where
  P          := badP
  A          := baseA
  f          := goodAlphBadP
  classifier := goodClf
  benchmark  := goodBench

theorem A2_independent :
    ∃ S : PhysicalAwareSystem,
      (AlphabetizationClosure S ∧ HonestlyClassifies S ∧ EmpiricallyAnchored S 0.03) ∧
      ¬ ThermodynamicGrounding S := by
  refine ⟨failA2System, ⟨?_, ?_, ?_⟩, ?_⟩
  ·
    exact ⟨[], fun _ => rfl⟩
  ·
    exact ⟨[], rfl⟩
  ·
    intro e he
    have heq : e = ({ predicted := 0, measured := 0, errorBound := 1 } :
        BenchmarkExperiment) := List.mem_singleton.mp he
    subst heq
    simp only [abs_zero, sub_zero, mul_one]
    norm_num
  ·
    change ¬ (0 : ℝ) < -1
    norm_num

def badClf : HonestClassifier baseA where
  classify   := fun _ => ProofKind.unclassified
  decGenuine := fun _ => inferInstance

def failA3System : PhysicalAwareSystem where
  P          := baseP
  A          := baseA
  f          := goodAlph
  classifier := badClf
  benchmark  := goodBench

theorem A3_independent :
    ∃ S : PhysicalAwareSystem,
      (AlphabetizationClosure S ∧ ThermodynamicGrounding S ∧ EmpiricallyAnchored S 0.03) ∧
      ¬ HonestlyClassifies S := by
  refine ⟨failA3System, ⟨?_, ?_, ?_⟩, ?_⟩
  ·
    exact ⟨[], fun _ => rfl⟩
  ·
    change (0 : ℝ) < 295
    norm_num
  ·
    intro e he
    have heq : e = ({ predicted := 0, measured := 0, errorBound := 1 } :
        BenchmarkExperiment) := List.mem_singleton.mp he
    subst heq
    simp only [abs_zero, sub_zero, mul_one]
    norm_num
  ·
    rintro ⟨d, hd⟩
    simp only [failA3System, badClf] at hd
    exact absurd hd (by decide)

def badBench : EmpiricalBenchmark where
  experiments := [{ predicted := 10, measured := 0, errorBound := 1 }]
  nonempty    := by simp

def failA4System : PhysicalAwareSystem where
  P          := baseP
  A          := baseA
  f          := goodAlph
  classifier := goodClf
  benchmark  := badBench

theorem A4_independent :
    ∃ S : PhysicalAwareSystem,
      (AlphabetizationClosure S ∧ ThermodynamicGrounding S ∧ HonestlyClassifies S) ∧
      ¬ EmpiricallyAnchored S 0.03 := by
  refine ⟨failA4System, ⟨?_, ?_, ?_⟩, ?_⟩
  ·
    exact ⟨[], fun _ => rfl⟩
  ·
    change (0 : ℝ) < 295
    norm_num
  ·
    exact ⟨[], rfl⟩
  ·
    intro h
    have he := h ({ predicted := 10, measured := 0, errorBound := 1 } :
        BenchmarkExperiment) (List.mem_singleton.mpr rfl)
    simp only [sub_zero, mul_one] at he
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at he
    norm_num at he

theorem awareness_conditions_independent :
    (∃ S : PhysicalAwareSystem,
        (ThermodynamicGrounding S ∧ HonestlyClassifies S ∧ EmpiricallyAnchored S 0.03) ∧
        ¬ AlphabetizationClosure S) ∧
    (∃ S : PhysicalAwareSystem,
        (AlphabetizationClosure S ∧ HonestlyClassifies S ∧ EmpiricallyAnchored S 0.03) ∧
        ¬ ThermodynamicGrounding S) ∧
    (∃ S : PhysicalAwareSystem,
        (AlphabetizationClosure S ∧ ThermodynamicGrounding S ∧ EmpiricallyAnchored S 0.03) ∧
        ¬ HonestlyClassifies S) ∧
    (∃ S : PhysicalAwareSystem,
        (AlphabetizationClosure S ∧ ThermodynamicGrounding S ∧ HonestlyClassifies S) ∧
        ¬ EmpiricallyAnchored S 0.03) :=
  ⟨A1_independent, A2_independent, A3_independent, A4_independent⟩

theorem empiricallyAnchored_mono_eps {S : PhysicalAwareSystem} {ε ε' : ℝ}
    (h : EmpiricallyAnchored S ε) (hεε' : ε ≤ ε')
    (hnn : ∀ e ∈ S.benchmark.experiments, (0 : ℝ) ≤ e.errorBound) :
    EmpiricallyAnchored S ε' := by
  intro e he
  calc |e.predicted - e.measured|
      ≤ ε * e.errorBound  := h e he
    _ ≤ ε' * e.errorBound := mul_le_mul_of_nonneg_right hεε' (hnn e he)

theorem empiricallyAnchored_of_sublist {S : PhysicalAwareSystem} {ε : ℝ}
    {B' : EmpiricalBenchmark}
    (hsub : List.Sublist B'.experiments S.benchmark.experiments)
    (h : EmpiricallyAnchored S ε) :
    EmpiricallyAnchored (S.withBenchmark B') ε := by
  intro e he
  exact h e (hsub.subset he)

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry awareness_conditions_independent
assert_no_sorry empiricallyAnchored_mono_eps
assert_no_sorry empiricallyAnchored_of_sublist
assert_pure_kernel A1_independent
assert_pure_kernel A2_independent
assert_pure_kernel A3_independent
assert_pure_kernel A4_independent
assert_pure_kernel awareness_conditions_independent
end PhysProof.Awareness
