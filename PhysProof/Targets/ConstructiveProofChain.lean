import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.Physics.QFT.Constructive.TransferMatrix
import PhysProof.Physics.QFT.Constructive.ClusterExpansion
import PhysProof.Physics.QFT.Constructive.ThermodynamicLimit
import PhysProof.Physics.QFT.Constructive.RenormalizationGroup
import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import PhysProof.Physics.QFT.Constructive.WickRotation
import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.QFT.TwoDimensional.YangMills2D
import Mathlib.Data.List.Basic

/-! Constructive Proof Chain — Formal DAG encoding the 10-step constructive QFT proof chain from lattice to mass gap. Each step tracks/sorry'd status and dependencies. -/

namespace PhysProof.Constructive

inductive ProofStatus where
  | proved : ProofStatus
  | partiallyDone : ProofStatus
  | sorryD : ProofStatus
  | millennium : ProofStatus
  deriving DecidableEq, Repr

instance : BEq ProofStatus where
  beq a b := decide (a = b)

instance : ToString ProofStatus where
  toString
    | .proved => "proved"
    | .partiallyDone => "partial"
    | .sorryD => "sorry'd"
    | .millennium => "MILLENNIUM"

structure ProofStep where
  name : String
  modulePath : String
  status : ProofStatus
  dependsOn : List ℕ
  keyResult : String
  output : String
  physicsContent : String
  deriving Repr

instance : BEq ProofStep where
  beq a b := a.name == b.name && a.modulePath == b.modulePath

instance : ToString ProofStep where
  toString s := s!"{s.name} [{s.status}] -- {s.output}"

def constructiveProofChain : List ProofStep := [
  { name := "Lattice Gauge Theory"
    modulePath :=
      "Physics.QFT.Constructive.LatticeGaugeTheory"
    status := .proved
    dependsOn := []
    keyResult := "wilsonAction_gauge_invariant"
    output := "Wilson action, gauge invariance, " ++
      "plaquette variables on finite lattice"
    physicsContent := "Z_L^d lattice, link vars " ++
      "U in G, S_W = b sum(1 - ReTr U_p/N)" },
  { name := "Transfer Matrix"
    modulePath :=
      "Physics.QFT.Constructive.TransferMatrix"
    status := .partiallyDone
    dependsOn := [0]
    keyResult := "transferMatrix_kernel_symm"
    output := "Self-adjoint positive kernel T, " ++
      "gap = -log(lam1/lam0)/a"
    physicsContent := "T on L^2(G^links, Haar). " ++
      "Kinetic + potential. T = A^dag A." },
  { name := "Cluster Expansion"
    modulePath :=
      "Physics.QFT.Constructive.ClusterExpansion"
    status := .partiallyDone
    dependsOn := [0]
    keyResult := "cluster_expansion_convergence"
    output := "Finite pressure-surrogate bound; " ++
      "KP convergence + rate m OPEN"
    physicsContent := "KP criterion stated. Full " ++
      "cluster sums + gap >= m not yet proved." },
  { name := "Thermodynamic Limit"
    modulePath :=
      "Physics.QFT.Constructive.ThermodynamicLimit"
    status := .sorryD
    dependsOn := [1, 2]
    keyResult := "thermodynamic_limit_preserves_gap"
    output := "Infinite-volume Schwinger functions " ++
      "with mass gap >= m"
    physicsContent := "Lambda_L -> Z^d. Uniform " ++
      "bounds from cluster expansion." },
  { name := "Renormalization Group"
    modulePath :=
      "Physics.QFT.Constructive.RenormalizationGroup"
    status := .partiallyDone
    dependsOn := [2, 3]
    keyResult := "asymptotic_freedom_SUN"
    output := "RG flow, beta = -b0 g^3, " ++
      "coupling control across scales"
    physicsContent := "Block-spin RG. b0 = " ++
      "11N/(48pi^2). g(a)->0 as a->0." },
  { name := "Continuum Limit"
    modulePath :=
      "Physics.QFT.Constructive.ContinuumLimit"
    status := .millennium
    dependsOn := [3, 4]
    keyResult := "none: open problem"
    output := "Continuum Schwinger functions " ++
      "with Delta > 0 as a -> 0"
    physicsContent := "THE core challenge. " ++
      "Balaban: UV stable but gap open." },
  { name := "Wick Rotation"
    modulePath :=
      "Physics.QFT.Constructive.WickRotation"
    status := .partiallyDone
    dependsOn := []
    keyResult := "exists_gapped_vector_schwingerTwoPointB_decay"
    output := "|<v, exp(-tau*H) v>| <= " ++
      "exp(-Delta*tau)*|v|^2 for some v != 0 " ++
      "with energy >= Delta"
    physicsContent := "exp(iS) -> exp(-S_E). " ++
      "Decay rate >= mass gap." },
  { name := "OS Reconstruction"
    modulePath := "Physics.QFT.Reconstruction.OneField"
    status := .proved
    dependsOn := [5, 6]
    keyResult := "os_reconstruction_with_mass_gap_unconditional"
    output := "Wightman theory (H, Omega, phi, U) " ++
      "with mass gap Delta > 0"
    physicsContent := "Euclidean -> Minkowski. " ++
      "H from Hille-Yosida. Gap transfers." },
  { name := "Non-Triviality"
    modulePath := "Physics.QFT.Axioms.WightmanAxioms"
    status := .proved
    dependsOn := []
    keyResult := "WightmanTheory.isNonGaussian"
    output := "Theory is interacting, not free: " ++
      "isNontrivial predicate"
    physicsContent := "W_4^c != 0 means " ++
      "interacting. Prize needs non-free." },
  { name := "Mass Gap"
    modulePath := "Targets.YangMillsMassGap"
    status := .millennium
    dependsOn := [5, 7, 8]
    keyResult := "yang_mills_existence_and_mass_gap"
    output := "Non-trivial Wightman QFT with " ++
      "mass gap Delta > 0"
    physicsContent := "Clay Millennium Prize. " ++
      "sigma(H) = {0} union [Delta, inf)." }
]

def toyModelValidation : ProofStep :=
  { name := "2D Yang-Mills Validation"
    modulePath :=
      "Physics.QFT.TwoDimensional.YangMills2D"
    status := .proved
    dependsOn := [0, 1]
    keyResult := "massGap_2D_SUN_pos"
    output := "Exact Delta = g^2 (N^2-1)/(4N) " ++
      "via transfer matrix"
    physicsContent := "2D YM exactly solvable. " ++
      "Migdal formula. Gap = g^2 (N^2-1)/(4N)." }

def bakryEmeryStep : ProofStep :=
  { name := "Bakry-Emery Curvature"
    modulePath :=
      "Algebra.LieGroup.SpecialOrthogonalGroup"
    status := .proved
    dependsOn := []
    keyResult := "bakryEmeryCurvature_SUN"
    output := "Ric(SU(N)) = N/4, LSI seed " ++
      "for cluster expansion"
    physicsContent := "Positive Ricci on SU(N) " ++
      "gives LSI. Curvature N/4." }

def kpMarginStep : ProofStep :=
  { name := "KP Margin"
    modulePath :=
      "Physics.QFT.Constructive.ClusterExpansion"
    status := .proved
    dependsOn := [2]
    keyResult := "kpMargin"
    output := "Resilience of cluster expansion" ++
      " under activity perturbation"
    physicsContent := "Polymer expansion has a " ++
      "margin absorbing RG perturbations." }

def informationBridgeStep : ProofStep :=
  { name := "Split Property + Petz Recovery"
    modulePath :=
      "Physics.QFT.Axioms.HaagKastler"
    status := .partiallyDone
    dependsOn := []
    keyResult := "petzRecoveryBound"
    output := "1 - F <= Ce^{-2mr}: gap " ++
      "controls info recovery"
    physicsContent := "Mass gap controls Petz " ++
      "recovery fidelity exponentially." }

def chainLength : ℕ := constructiveProofChain.length

def provedStepCount : ℕ :=
  (constructiveProofChain.filter (·.status == .proved)).length

def sorryStepCount : ℕ :=
  (constructiveProofChain.filter (fun s =>
    s.status == .sorryD || s.status == .millennium)).length

def partialStepCount : ℕ :=
  (constructiveProofChain.filter (·.status == .partiallyDone)).length

theorem chain_has_ten_steps :
    constructiveProofChain.length = 10 := by
  rfl

theorem three_steps_proved : provedStepCount = 3 := by
  rfl

theorem three_steps_sorry : sorryStepCount = 3 := by
  rfl

theorem four_steps_partial : partialStepCount = 4 := by
  rfl

theorem deps_in_range :
    ∀ step ∈ constructiveProofChain,
    ∀ i ∈ step.dependsOn,
      i < constructiveProofChain.length := by
  simp only [constructiveProofChain]
  decide

theorem chain_acyclic :
    ∀ (n : ℕ)
    (hn : n < constructiveProofChain.length),
    ∀ i ∈ (constructiveProofChain[n]'hn).dependsOn,
      i < n := by
  simp only [constructiveProofChain]
  decide

theorem millennium_concentration :
    sorryStepCount ≤ 4 := by
  decide

theorem toyModel_proved :
    toyModelValidation.status = .proved := by
  rfl

theorem bakryEmery_proved :
    bakryEmeryStep.status = .proved := by
  rfl

def getStep (n : ℕ) : Option ProofStep :=
  constructiveProofChain[n]?

def getDependencies (n : ℕ) :
    List ProofStep :=
  match constructiveProofChain[n]? with
  | some step =>
    step.dependsOn.filterMap
      (constructiveProofChain[·]?)
  | none => []

def getDependents (n : ℕ) :
    List (ProofStep × ℕ) :=
  (constructiveProofChain.zipIdx).filter
    (fun (step, _) => n ∈ step.dependsOn)

def isReady (n : ℕ) : Bool :=
  match constructiveProofChain[n]? with
  | some step =>
    step.dependsOn.all (fun i =>
      match constructiveProofChain[i]? with
      | some dep => dep.status == .proved
      | none => false)
  | none => false

def actionableSteps :
    List (ProofStep × ℕ) :=
  (constructiveProofChain.zipIdx).filter
    (fun (step, n) =>
      !(step.status == .proved) &&
      isReady n)

def fullChain : List ProofStep :=
  constructiveProofChain ++
    [toyModelValidation, bakryEmeryStep,
     kpMarginStep, informationBridgeStep]

def totalProved : ℕ :=
  (fullChain.filter (·.status == .proved)).length

theorem total_proved_count : totalProved = 6 := by
  rfl

end PhysProof.Constructive
