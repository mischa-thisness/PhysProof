import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic

/-! AWARENESS — four-condition predicate — Four-condition operational definition of AWARENESS (small caps, technical sense), anchoring the paper The Participatory Proof. -/

namespace PhysProof.Awareness

structure PhysicalSystem where
  state       : Type
  evolution   : state → state
  temperature : ℝ

structure DiscreteAlphabet where
  sym : Type
  decEq : DecidableEq sym

structure Alphabetizer (P : PhysicalSystem) (A : DiscreteAlphabet) where
  interp : List A.sym → List A.sym → List A.sym
  enc    : P.state → List A.sym
  f      : P.state → List A.sym

inductive ProofKind
  | genuine
  | specified
  | axiomDischarged
  | vacuous
  | unclassified
  deriving DecidableEq, Inhabited

structure HonestClassifier (A : DiscreteAlphabet) where
  classify     : List A.sym → ProofKind
  decGenuine   : ∀ d, Decidable (classify d = ProofKind.genuine)

structure BenchmarkExperiment where
  predicted  : ℝ
  measured   : ℝ
  errorBound : ℝ

structure EmpiricalBenchmark where
  experiments : List BenchmarkExperiment
  nonempty    : experiments ≠ []

structure PhysicalAwareSystem where
  P          : PhysicalSystem
  A          : DiscreteAlphabet
  f          : Alphabetizer P A
  classifier : HonestClassifier A
  benchmark  : EmpiricalBenchmark

namespace PhysicalAwareSystem

variable (S : PhysicalAwareSystem)

def AlphabetizationClosure : Prop :=
  ∃ code : List S.A.sym, ∀ p : S.P.state,
    S.f.interp code (S.f.enc p) = S.f.f p

def ThermodynamicGrounding : Prop :=
  0 < S.P.temperature

def HonestlyClassifies : Prop :=
  ∃ d : List S.A.sym, S.classifier.classify d = ProofKind.genuine

def EmpiricallyAnchored (ε : ℝ) : Prop :=
  ∀ e ∈ S.benchmark.experiments, |e.predicted - e.measured| ≤ ε * e.errorBound

def IsAware (ε : ℝ) : Prop :=
  AlphabetizationClosure S ∧
  ThermodynamicGrounding S ∧
  HonestlyClassifies S ∧
  EmpiricallyAnchored S ε

end PhysicalAwareSystem

end PhysProof.Awareness
