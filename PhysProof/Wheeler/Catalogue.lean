import PhysProof.Wheeler.Basic
import PhysProof.Wheeler.Architecture
import PhysProof.Wheeler.InformationReduction
import PhysProof.Wheeler.Discreteness
import PhysProof.Wheeler.Reversibility
import PhysProof.Wheeler.Thermodynamics
import PhysProof.Wheeler.Simulation
import Mathlib.Logic.Function.Basic
import PhysProof.Util.AssertPureKernel

/-! Wheeler — Catalogue & Honest-Count Omnibus (all 48) — The capstone of the Wheeler subtree. classifyMetaphor assigns every one of Wheeler's 48 metaphors an honest FormalStatus. -/

set_option linter.style.longLine false

namespace PhysProof.Wheeler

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

example : classifyMetaphor ⟨45, by norm_num⟩ = FormalStatus.hasKernel := rfl

example : classifyMetaphor ⟨25, by norm_num⟩ = FormalStatus.philosophical := rfl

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

end PhysProof.Wheeler

namespace PhysProof.Wheeler
assert_pure_kernel recursive_iteration_semigroup
assert_pure_kernel classifyMetaphor_uses_all_buckets
assert_pure_kernel count_hasKernel
assert_pure_kernel count_reuseCited
assert_pure_kernel count_structuralOnly
assert_pure_kernel count_philosophical
assert_pure_kernel counts_partition
end PhysProof.Wheeler
