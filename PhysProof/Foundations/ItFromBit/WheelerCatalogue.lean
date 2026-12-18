import PhysProof.Foundations.CellularAutomata
import PhysProof.Foundations.ReversibleComputation
import PhysProof.Foundations.InformationThermodynamics.MargolusLevitin
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wheeler Universe-as-Computer Catalogue — Consolidated 48-metaphor formalization across architecture, information reduction, discreteness, reversibility, simulation, and thermodynamics. -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

open PhysProof.Axioms InformationThermodynamics

inductive FormalStatus
  | hasKernel
  | reuseCited
  | structuralOnly
  | philosophical
  deriving DecidableEq, Repr, Inhabited

inductive Cluster
  | architecture
  | infoLogicMath
  | discreteness
  | mechanism
  | thermoHolography
  | simulationMind
  | memoryProcessLife
  deriving DecidableEq, Repr, Inhabited

abbrev MetaphorId := Fin 48

structure MetaphorEntry where
  id : MetaphorId
  cluster : Cluster
  status : FormalStatus
  deriving DecidableEq, Repr

def entry (k : MetaphorId) (c : Cluster) (s : FormalStatus) : MetaphorEntry :=
  ⟨k, c, s⟩

theorem card_metaphorId : Fintype.card MetaphorId = 48 := by
  simp [MetaphorId]

def serialRun {S : Type*} (f : S → S) (n : ℕ) : S → S := f^[n]

theorem serialRun_add {S : Type*} (f : S → S) (m n : ℕ) (x : S) :
    serialRun f (m + n) x = serialRun f m (serialRun f n x) := by
  simp only [serialRun, Function.iterate_add_apply]

def parallelRun {ι : Type*} {S : ι → Type*} (f : ∀ i, S i → S i) :
    (∀ i, S i) → (∀ i, S i) :=
  fun s i => f i (s i)

theorem parallelRun_iterate {ι : Type*} {S : ι → Type*} (f : ∀ i, S i → S i)
    (n : ℕ) (s : ∀ i, S i) (i : ι) :
    (parallelRun f)^[n] s i = (f i)^[n] (s i) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      rfl

theorem homogeneous_array_card {S : Type*} [Fintype S] (n : ℕ) :
    Fintype.card (Fin n → S) = Fintype.card S ^ n := by
  simp [Fintype.card_fun]

theorem heterogeneous_array_card {n : ℕ} (S : Fin n → Type*) [∀ i, Fintype (S i)] :
    Fintype.card (∀ i, S i) = ∏ i, Fintype.card (S i) :=
  Fintype.card_pi

structure NetworkMachine {ι : Type*} (S : ι → Type*) where
  adj : ι → ι → Prop
  update : ∀ i, (∀ j, S j) → S i

def NetworkMachine.globalStep {ι : Type*} {S : ι → Type*}
    (M : NetworkMachine S) : (∀ i, S i) → (∀ i, S i) :=
  fun s i => M.update i s

def NetworkMachine.ofParallel {ι : Type*} {S : ι → Type*}
    (f : ∀ i, S i → S i) : NetworkMachine S :=
  { adj := fun _ _ => False, update := fun i s => f i (s i) }

theorem ofParallel_globalStep {ι : Type*} {S : ι → Type*} (f : ∀ i, S i → S i) :
    (NetworkMachine.ofParallel f).globalStep = parallelRun f := rfl

def NetworkMachine.asyncStep {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (M : NetworkMachine S) (i : ι) : (∀ j, S j) → (∀ j, S j) :=
  fun s => Function.update s i (M.update i s)

def NetworkMachine.LocalUpdates {ι : Type*} {S : ι → Type*}
    (M : NetworkMachine S) : Prop :=
  ∀ (i : ι) (s t : ∀ j, S j), s i = t i → M.update i s = M.update i t

theorem NetworkMachine.ofParallel_localUpdates {ι : Type*} {S : ι → Type*}
    (f : ∀ i, S i → S i) : (NetworkMachine.ofParallel f).LocalUpdates := by
  intro i s t hst
  change f i (s i) = f i (t i)
  rw [hst]

theorem NetworkMachine.asyncStep_comm {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (M : NetworkMachine S) (hM : M.LocalUpdates) {i j : ι} (hij : i ≠ j)
    (s : ∀ k, S k) :
    M.asyncStep i (M.asyncStep j s) = M.asyncStep j (M.asyncStep i s) := by
  simp only [NetworkMachine.asyncStep]
  have hi : M.update i (Function.update s j (M.update j s)) = M.update i s :=
    hM i _ s (Function.update_of_ne hij (M.update j s) s)
  have hj : M.update j (Function.update s i (M.update i s)) = M.update j s :=
    hM j _ s (Function.update_of_ne hij.symm (M.update i s) s)
  rw [hi, hj]
  exact (Function.update_comm hij (M.update i s) (M.update j s) s).symm

theorem NetworkMachine.ofParallel_asyncStep_comm {ι : Type*} {S : ι → Type*}
    [DecidableEq ι] (f : ∀ i, S i → S i) {i j : ι} (hij : i ≠ j) (s : ∀ k, S k) :
    (NetworkMachine.ofParallel f).asyncStep i ((NetworkMachine.ofParallel f).asyncStep j s)
      = (NetworkMachine.ofParallel f).asyncStep j ((NetworkMachine.ofParallel f).asyncStep i s) :=
  NetworkMachine.asyncStep_comm _ (NetworkMachine.ofParallel_localUpdates f) hij s

def nand (a b : Bool) : Bool := !(a && b)

theorem nand_functional_completeness :
    ∀ a b : Bool,
      (!a = nand a a) ∧
      ((a && b) = nand (nand a b) (nand a b)) ∧
      ((a || b) = nand (nand a a) (nand b b)) := by
  decide

def infoComputationEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv.symm).trans finFunctionFinEquiv

theorem infoComputation_bijective (n : ℕ) :
    Function.Bijective (infoComputationEquiv n) :=
  (infoComputationEquiv n).bijective

theorem info_computation_card (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n := by
  simpa using homogeneous_array_card (S := Bool) n

theorem finitism_eventual_periodicity {S : Type*} [Finite S] (g : S → S) (x : S) :
    ∃ m p : ℕ, 0 < p ∧ g^[m + p] x = g^[m] x := by
  obtain ⟨a, b, hab, hfx⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] x)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b - a, Nat.sub_pos_of_lt h, by
      rw [Nat.add_sub_cancel' h.le]; exact hfx.symm⟩
  · exact ⟨b, a - b, Nat.sub_pos_of_lt h, by
      rw [Nat.add_sub_cancel' h.le]; exact hfx⟩

theorem finitism_periodic_of_bijective {S : Type*} [Finite S] (g : S → S)
    (hg : Function.Injective g) (x : S) : ∃ p : ℕ, 0 < p ∧ g^[p] x = x := by
  obtain ⟨m, p, hp, hmp⟩ := finitism_eventual_periodicity g x
  refine ⟨p, hp, ?_⟩
  have hinj : Function.Injective (g^[m]) := hg.iterate m
  apply hinj
  rw [← Function.iterate_add_apply]
  exact hmp

theorem digital_approximates_analogue (x : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, |x - (q : ℝ)| < ε :=
  exists_rat_near x hε

theorem ca_reversible_conserves_information {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (hrev : ca.IsReversible) (n : ℕ) :
    Function.Injective (ca.evolve · n) :=
  reversible_CA_information_conservation ca hrev n

theorem ca_evolve_globalRule_comm {S : Type*} [Fintype S] [DecidableEq S]
    (ca : CellularAutomaton S) (config : Configuration S) (n : ℕ) :
    ca.evolve config (n + 1) = ca.globalRule (ca.evolve config n) := by
  induction n generalizing config with
  | zero => rfl
  | succ n ih =>
      show ca.evolve (ca.globalRule config) (n + 1)
          = ca.globalRule (ca.evolve config (n + 1))
      rw [ih (ca.globalRule config)]
      rfl

theorem finite_reversible_trichotomy {S : Type*} [Finite S] (f : S → S) :
    (Function.Injective f ↔ Function.Bijective f) ∧
    (Function.Surjective f ↔ Function.Bijective f) :=
  ⟨⟨fun h => ⟨h, (Finite.injective_iff_surjective).mp h⟩, fun h => h.injective⟩,
   ⟨fun h => ⟨(Finite.injective_iff_surjective).mpr h, h⟩, fun h => h.surjective⟩⟩

theorem fredkin_reversible : Function.Bijective fredkinGate := fredkinGate_bijective

theorem toffoli_reversible : Function.Bijective toffoliGate := toffoliGate_bijective

theorem fredkin_surjective_via_trichotomy : Function.Surjective fredkinGate :=
  (finite_reversible_trichotomy fredkinGate).2.mpr fredkin_reversible

def asyncStep {ι : Type*} [DecidableEq ι] {S : Type*}
    (f : ι → S → S) (i : ι) (s : ι → S) : ι → S :=
  fun j => if j = i then f i (s i) else s j

theorem asyncStep_eq_of_ne {ι : Type*} [DecidableEq ι] {S : Type*}
    (f : ι → S → S) (i j : ι) (s : ι → S) (h : j ≠ i) :
    asyncStep f i s j = s j := by
  simp [asyncStep, h]

def NondetStep (S : Type*) : Type _ := S → S → Prop

def Deterministic {S : Type*} (R : NondetStep S) : Prop :=
  ∀ a b c, R a b → R a c → b = c

def funRel {S : Type*} (f : S → S) : NondetStep S := fun a b => f a = b

theorem funRel_deterministic {S : Type*} (f : S → S) : Deterministic (funRel f) := by
  intro a b c hb hc
  exact hb.symm.trans hc

def Simulates {A B : Type*} (h : A → B) (f : A → A) (g : B → B) : Prop :=
  ∀ a, h (f a) = g (h a)

theorem simulation_preserves_orbits {A B : Type*} (h : A → B) (f : A → A) (g : B → B)
    (hsim : Simulates h f g) (n : ℕ) (a : A) :
    h (f^[n] a) = g^[n] (h a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsim, ih]

theorem simulation_exists_injective_encoding {A : Type*} [Countable A] :
    ∃ enc : A → ℕ, Function.Injective enc := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  exact ⟨f, hf⟩

structure SelfModel (S : Type*) where
  model : S → S

structure ProgrammaticProjection (Real Apparent : Type*) where
  project : Real → Apparent

structure Programmable (S I : Type*) where
  interpret : I → S → S

def SelfModel.trivial (S : Type*) : SelfModel S := ⟨id⟩

theorem wheeler_finite_energy_bounds_orthogonalization_time (e : OrthogonalizingEvolution) :
    piHbarHalfJouleSeconds / e.meanEnergyJoules ≤ e.durationSeconds := by
  have hE := e.meanEnergyJoules_pos
  have h := margolus_levitin_action_lower_bound e
  rw [div_le_iff₀ hE]
  linarith [h, mul_comm e.meanEnergyJoules e.durationSeconds]

theorem wheeler_orthogonalization_time_pos (e : OrthogonalizingEvolution) :
    0 < piHbarHalfJouleSeconds / e.meanEnergyJoules :=
  div_pos piHbarHalfJouleSeconds_pos e.meanEnergyJoules_pos

theorem wheeler_fairCoin_entropy_eq_log_two :
    PhysProof.InformationTheory.H PhysProof.InformationTheory.fairCoin = Real.log 2 :=
  PhysProof.LandauerErasure.H_fairCoin

theorem recursive_iteration_semigroup {S : Type*} (f : S → S) (m n : ℕ) (x : S) :
    serialRun f (m + n) x = serialRun f m (serialRun f n x) :=
  serialRun_add f m n x

structure Memory (S A : Type*) where
  read : S → A
  write : A → S → S

structure AdminHierarchy (ι : Type*) where
  supervises : ι → ι → Prop

def classifyMetaphor (i : MetaphorId) : FormalStatus :=
  match i.val with
  | 0  => .hasKernel
  | 1  => .hasKernel
  | 2  => .reuseCited
  | 3  => .structuralOnly
  | 4  => .hasKernel
  | 5  => .hasKernel
  | 6  => .hasKernel
  | 7  => .reuseCited
  | 8  => .philosophical
  | 9  => .structuralOnly
  | 10 => .philosophical
  | 11 => .hasKernel
  | 12 => .hasKernel
  | 13 => .reuseCited
  | 14 => .hasKernel
  | 15 => .hasKernel
  | 16 => .structuralOnly
  | 17 => .structuralOnly
  | 18 => .hasKernel
  | 19 => .structuralOnly
  | 20 => .philosophical
  | 21 => .reuseCited
  | 22 => .structuralOnly
  | 23 => .reuseCited
  | 24 => .hasKernel
  | 25 => .philosophical
  | 26 => .structuralOnly
  | 27 => .reuseCited
  | 28 => .structuralOnly
  | 29 => .hasKernel
  | 30 => .philosophical
  | 31 => .reuseCited
  | 32 => .reuseCited
  | 33 => .hasKernel
  | 34 => .hasKernel
  | 35 => .hasKernel
  | 36 => .philosophical
  | 37 => .philosophical
  | 38 => .philosophical
  | 39 => .philosophical
  | 40 => .structuralOnly
  | 41 => .philosophical
  | 42 => .philosophical
  | 43 => .structuralOnly
  | 44 => .structuralOnly
  | 45 => .hasKernel
  | 46 => .reuseCited
  | 47 => .hasKernel
  | _  => .philosophical

theorem classifyMetaphor_uses_all_buckets : Function.Surjective classifyMetaphor := by
  intro s
  cases s with
  | hasKernel      => exact ⟨⟨0, by norm_num⟩, rfl⟩
  | reuseCited     => exact ⟨⟨2, by norm_num⟩, rfl⟩
  | structuralOnly => exact ⟨⟨3, by norm_num⟩, rfl⟩
  | philosophical  => exact ⟨⟨8, by norm_num⟩, rfl⟩

theorem count_hasKernel :
    (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.hasKernel)).card = 17 := by
  decide

theorem count_reuseCited :
    (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.reuseCited)).card = 9 := by
  decide

theorem count_structuralOnly :
    (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.structuralOnly)).card = 11 := by
  decide

theorem count_philosophical :
    (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.philosophical)).card = 11 := by
  decide

theorem counts_partition :
    (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.hasKernel)).card
      + (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.reuseCited)).card
      + (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.structuralOnly)).card
      + (Finset.univ.filter (fun m => classifyMetaphor m = FormalStatus.philosophical)).card
      = Fintype.card MetaphorId := by
  rw [card_metaphorId]; decide

assert_pure_kernel serialRun_add
assert_pure_kernel parallelRun_iterate
assert_pure_kernel homogeneous_array_card
assert_pure_kernel heterogeneous_array_card
assert_pure_kernel NetworkMachine.ofParallel_localUpdates
assert_pure_kernel NetworkMachine.asyncStep_comm
assert_pure_kernel NetworkMachine.ofParallel_asyncStep_comm
assert_pure_kernel nand_functional_completeness
assert_pure_kernel infoComputation_bijective
assert_pure_kernel info_computation_card
assert_pure_kernel finitism_eventual_periodicity
assert_pure_kernel finitism_periodic_of_bijective
assert_pure_kernel digital_approximates_analogue
assert_pure_kernel ca_evolve_globalRule_comm
assert_pure_kernel finite_reversible_trichotomy
assert_pure_kernel fredkin_surjective_via_trichotomy
assert_pure_kernel asyncStep_eq_of_ne
assert_pure_kernel funRel_deterministic
assert_pure_kernel simulation_preserves_orbits
assert_pure_kernel simulation_exists_injective_encoding
assert_pure_kernel wheeler_finite_energy_bounds_orthogonalization_time
assert_pure_kernel wheeler_orthogonalization_time_pos
assert_pure_kernel wheeler_fairCoin_entropy_eq_log_two
assert_pure_kernel recursive_iteration_semigroup
assert_pure_kernel classifyMetaphor_uses_all_buckets
assert_pure_kernel count_hasKernel
assert_pure_kernel count_reuseCited
assert_pure_kernel count_structuralOnly
assert_pure_kernel count_philosophical
assert_pure_kernel counts_partition

end PhysProof.Wheeler
