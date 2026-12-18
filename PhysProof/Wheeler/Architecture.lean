import PhysProof.Wheeler.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import PhysProof.Util.AssertPureKernel

/-! Architecture — Wheeler's first seven metaphors (plus 13) ask what kind of computer the universe might resemble: serial (1, a Turing machine / one-dimensional tape). -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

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

example : serialRun (fun n : ℕ => n + 1) 3 0 = 3 := by decide
example (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simpa using homogeneous_array_card (S := Bool) n

example (s : Fin 2 → Bool) :
    (NetworkMachine.ofParallel (fun _ : Fin 2 => (! ·))).asyncStep 0
        ((NetworkMachine.ofParallel (fun _ : Fin 2 => (! ·))).asyncStep 1 s)
      = (NetworkMachine.ofParallel (fun _ : Fin 2 => (! ·))).asyncStep 1
        ((NetworkMachine.ofParallel (fun _ : Fin 2 => (! ·))).asyncStep 0 s) :=
  NetworkMachine.ofParallel_asyncStep_comm _ (by decide) s

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel serialRun_add
assert_pure_kernel parallelRun_iterate
assert_pure_kernel homogeneous_array_card
assert_pure_kernel heterogeneous_array_card
assert_pure_kernel NetworkMachine.ofParallel_localUpdates
assert_pure_kernel NetworkMachine.asyncStep_comm
assert_pure_kernel NetworkMachine.ofParallel_asyncStep_comm
end PhysProof.Wheeler
