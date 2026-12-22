import PhysProof.Foundations.Computability.CounterUniversality.RecursiveEnumeration
import PhysProof.Targets.SpectralGap.TilePatterns

/-! Loader Program — Program `n` writes `n + 1` into one register and then runs a fixed machine. -/

namespace PhysProof.SpectralGap

open PhysProof.CounterUniversality

variable {Q J : Type} [DecidableEq J]

abbrev LoaderPoint (Q : Type) (n : ℕ) := Fin (n + 1) × Option Q

def loader (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    LoaderPoint Q n → Counter.Instr (LoaderPoint Q n) J
  | (i, none) => .inc r (if i.val = 0 then (0, some M.start) else (⟨i.val - 1, by omega⟩, none))
  | (_, some q) =>
    match M.instr q with
    | .halt => .halt
    | .inc j p => .inc j (0, some p)
    | .test j z d => .test j (0, some z) (0, some d)

def loaderStart (Q : Type) (n : ℕ) : LoaderPoint Q n := (Fin.last n, none)

theorem loader_run_load (M : Counter.Machine Q J) (r : J) (n k : ℕ) (hk : k ≤ n) :
    progRun (loader M r n) (loaderStart Q n) k =
      ⟨(⟨n - k, by omega⟩, none), Function.update (fun _ => 0) r k⟩ := by
  induction k with
  | zero =>
    simp only [progRun, Function.iterate_zero, id_eq, loaderStart, Function.update_eq_self_iff.mpr]
    rfl
  | succ k ih =>
    rw [progRun_succ, ih (by omega)]
    have hne : n - k ≠ 0 := by omega
    simp only [progStep, loader, hne, ite_false, Function.update_self, Function.update_idem]
    rfl

theorem loader_run_machine (M : Counter.Machine Q J) (r : J) (n t : ℕ) :
    progRun (loader M r n) (loaderStart Q n) (n + 1 + t) =
      ⟨(0, some (Counter.run M (Function.update (fun _ => 0) r (n + 1)) t).state),
        (Counter.run M (Function.update (fun _ => 0) r (n + 1)) t).value⟩ := by
  induction t with
  | zero =>
    rw [add_zero, progRun_succ, loader_run_load M r n n le_rfl]
    simp only [progStep, loader, Nat.sub_self, ite_true, Function.update_self,
      Function.update_idem, Counter.run_zero]
  | succ t ih =>
    rw [← add_assoc, progRun_succ, ih, Counter.run_succ]
    set c := Counter.run M (Function.update (fun _ => 0) r (n + 1)) t
    cases hI : M.instr c.state with
    | halt => simp only [progStep, loader, Counter.next, hI]
    | inc j p => simp only [progStep, loader, Counter.next, hI]
    | test j z d =>
      simp only [progStep, loader, Counter.next, hI]
      split_ifs <;> rfl

omit [DecidableEq J] in
theorem loader_halt_iff (M : Counter.Machine Q J) (r : J) (n : ℕ) (q : Q) :
    loader M r n (0, some q) = .halt ↔ q = M.halt := by
  rw [← M.halt_iff]
  simp only [loader]
  cases M.instr q <;> simp

theorem loader_halts_iff (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    ProgHalts (loader M r n) (loaderStart Q n) ↔
      Counter.Halts M (Function.update (fun _ => 0) r (n + 1)) := by
  classical
  constructor
  · rintro ⟨T, hT⟩
    have hle : n + 1 ≤ T := by
      by_contra hlt
      rw [loader_run_load M r n T (by omega)] at hT
      simp [loader] at hT
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [loader_run_machine, loader_halt_iff] at hT
    have hex : ∃ t, (Counter.run M (Function.update (fun _ => 0) r (n + 1)) t).state = M.halt :=
      ⟨t, hT⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  · rintro ⟨t, ht, -⟩
    refine ⟨n + 1 + t, ?_⟩
    rw [loader_run_machine, loader_halt_iff]
    exact ht

theorem exists_loader {p : ℕ → Prop} (hp : REPred p) :
    ∃ (Q J : Type) (_ : Fintype Q) (_ : Fintype J) (_ : DecidableEq J)
      (M : Counter.Machine Q J) (r : J),
      ∀ n, p n ↔ ProgHalts (loader M r n) (loaderStart Q n) := by
  have hq : REPred fun a : Fin 1 → ℕ => p (a 0 - 1) :=
    hp.comp (Primrec.nat_sub.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0))
      (Primrec.const 1)).to_comp
  obtain ⟨Q, hQ, -, M, hM⟩ := TM2Macro.exists_counter hq
  refine ⟨Q, _, hQ, inferInstance, inferInstance, M, .inl (.inr 0), fun n => ?_⟩
  rw [loader_halts_iff]
  have h := hM fun _ => n + 1
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  have hin : TM2Macro.counterInput (fun _ : Fin 1 => n + 1) =
      Function.update (fun _ => 0) (.inl (.inr 0)) (n + 1) := by
    funext j
    rcases j with (k | i) | b
    · simp [TM2Macro.counterInput, TM2Macro.inputSlot]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [TM2Macro.counterInput, TM2Macro.inputSlot]
    · simp [TM2Macro.counterInput, TM2Macro.inputSlot]
  rw [hin]

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.exists_loader
