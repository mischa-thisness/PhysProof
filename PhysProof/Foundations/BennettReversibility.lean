import Mathlib.Algebra.Group.Basic
import Mathlib.Data.BitVec
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel
import PhysProof.Util.AssertPureKernel

/-! Compute, Copy, Uncompute — A list of 2T + 1 permutations adds the result of T steps of any map to the output, clears the scratch registers and keeps the input. No gate, bit or heat count. -/

namespace PhysProof.Foundations.BennettReversibility

variable {T : ℕ} {In Work Out : Type*}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure StepMachine (In Work Out : Type*) where
  encodeIn : In → Work
  step : Work → Work
  extractOut : Work → Out

abbrev Tape (T : ℕ) (Work : Type*) := Fin (T + 1) → Work

abbrev BennettState (T : ℕ) (Work Out : Type*) := Tape T Work × Out

def initTape [Zero Work] (T : ℕ) (a : Work) : Tape T Work :=
  fun i => if i.val = 0 then a else 0

def computePerm [AddGroup Work] (step : Work → Work) (k : Fin T) :
    Equiv.Perm (Tape T Work) where
  toFun t := Function.update t k.succ (t k.succ + step (t k.castSucc))
  invFun t := Function.update t k.succ (t k.succ - step (t k.castSucc))
  left_inv t := by simp [Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne]
  right_inv t := by simp [Function.update_of_ne (Fin.castSucc_lt_succ (i := k)).ne]

def onTape (g : Equiv.Perm (Tape T Work)) : Equiv.Perm (BennettState T Work Out) :=
  g.prodCongr (Equiv.refl Out)

def copyOutPerm [AddGroup Out] (extractOut : Work → Out) :
    Equiv.Perm (BennettState T Work Out) where
  toFun s := (s.1, s.2 + extractOut (s.1 (Fin.last T)))
  invFun s := (s.1, s.2 - extractOut (s.1 (Fin.last T)))
  left_inv s := by simp
  right_inv s := by simp

def computeList [AddGroup Work] (T : ℕ) (step : Work → Work) :
    List (Equiv.Perm (Tape T Work)) :=
  (List.finRange T).map (computePerm step)

def bennettSchedule [AddGroup Work] [AddGroup Out] (T : ℕ) (M : StepMachine In Work Out) :
    List (Equiv.Perm (BennettState T Work Out)) :=
  (computeList T M.step).map onTape ++ [copyOutPerm M.extractOut] ++
    ((computeList T M.step).reverse.map Equiv.symm).map onTape

def runPermList {α : Type*} (L : List (Equiv.Perm α)) (s : α) : α :=
  L.foldl (fun acc g => g acc) s

theorem runPermList_append {α : Type*} (L₁ L₂ : List (Equiv.Perm α)) (s : α) :
    runPermList (L₁ ++ L₂) s = runPermList L₂ (runPermList L₁ s) :=
  List.foldl_append

theorem runPermList_reverse_symm {α : Type*} (L : List (Equiv.Perm α)) (s : α) :
    runPermList (L.reverse.map Equiv.symm) (runPermList L s) = s := by
  induction L generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, runPermList_append]
    change g.symm (runPermList (gs.reverse.map Equiv.symm) (runPermList gs (g s))) = s
    rw [ih, Equiv.symm_apply_apply]

theorem runPermList_map_onTape (L : List (Equiv.Perm (Tape T Work))) (t : Tape T Work) (y : Out) :
    runPermList (L.map onTape) (t, y) = (runPermList L t, y) := by
  induction L generalizing t with
  | nil => rfl
  | cons g gs ih => exact ih (g t)

theorem bennettSchedule_length [AddGroup Work] [AddGroup Out] (M : StepMachine In Work Out) :
    (bennettSchedule T M).length = 2 * T + 1 := by
  simp only [bennettSchedule, computeList, List.length_append, List.length_map,
    List.length_reverse, List.length_finRange, List.length_cons, List.length_nil]
  omega

theorem runPermList_take_computeList [AddGroup Work] (step : Work → Work) (a : Work)
    (n : ℕ) (hn : n ≤ T) (i : Fin (T + 1)) :
    runPermList ((computeList T step).take n) (initTape T a) i =
      if i.val ≤ n then step^[i.val] a else 0 := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i.val = 0 <;> simp [runPermList, initTape, hi]
  | succ m ih =>
    have hm : m < T := hn
    have hlen : m < (computeList T step).length := by simpa [computeList] using hm
    have hget : (computeList T step)[m] = computePerm step ⟨m, hm⟩ := by simp [computeList]
    rw [List.take_succ_eq_append_getElem hlen, runPermList_append, hget]
    set t := runPermList ((computeList T step).take m) (initTape T a)
    change Function.update t (Fin.succ ⟨m, hm⟩)
      (t (Fin.succ ⟨m, hm⟩) + step (t (Fin.castSucc ⟨m, hm⟩))) i = _
    by_cases hi : i = Fin.succ ⟨m, hm⟩
    · subst hi
      rw [Function.update_self, ih hm.le, ih hm.le]
      simp [Function.iterate_succ_apply']
    · have hne : i.val ≠ m + 1 := fun hv => hi (Fin.ext hv)
      rw [Function.update_of_ne hi, ih hm.le]
      have hiff : i.val ≤ m ↔ i.val ≤ m + 1 := by omega
      simp only [hiff]

theorem runPermList_computeList_last [AddGroup Work] (step : Work → Work) (a : Work) :
    runPermList (computeList T step) (initTape T a) (Fin.last T) = step^[T] a := by
  have h := runPermList_take_computeList step a T le_rfl (Fin.last T)
  rwa [List.take_of_length_le (by simp [computeList]), Fin.val_last, ite_eq_left le_rfl] at h

theorem runPermList_bennettSchedule [AddGroup Work] [AddGroup Out]
    (M : StepMachine In Work Out) (x : In) (y : Out) :
    runPermList (bennettSchedule T M) (initTape T (M.encodeIn x), y) =
      (initTape T (M.encodeIn x), y + M.extractOut (M.step^[T] (M.encodeIn x))) := by
  rw [bennettSchedule, runPermList_append, runPermList_append,
    runPermList_map_onTape (computeList T M.step)]
  change runPermList _ (_, y + M.extractOut
    (runPermList (computeList T M.step) (initTape T (M.encodeIn x)) (Fin.last T))) = _
  rw [runPermList_map_onTape, runPermList_reverse_symm, runPermList_computeList_last]

def andShiftMachine : StepMachine (BitVec 3) (BitVec 3) (BitVec 1) where
  encodeIn := id
  step w := w &&& (w >>> 1)
  extractOut w := BitVec.ofBool (w.getLsbD 0)

theorem andShiftMachine_not_injective :
    ¬ Function.Injective (fun x : BitVec 3 =>
      andShiftMachine.extractOut (andShiftMachine.step^[2] (andShiftMachine.encodeIn x))) := by
  intro hinj
  have h : (0#3 : BitVec 3) = 4#3 := hinj (by decide)
  exact absurd h (by decide)

example : (runPermList (bennettSchedule 2 andShiftMachine)
    (initTape 2 7#3, 0#1)) = (initTape 2 7#3, 1#1) :=
  runPermList_bennettSchedule andShiftMachine 7#3 0#1

assert_pure_kernel runPermList_reverse_symm
assert_pure_kernel bennettSchedule_length
assert_pure_kernel runPermList_computeList_last
assert_pure_kernel runPermList_bennettSchedule
assert_pure_kernel andShiftMachine_not_injective

end PhysProof.Foundations.BennettReversibility
