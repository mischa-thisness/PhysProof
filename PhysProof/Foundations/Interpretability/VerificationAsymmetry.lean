import Mathlib.Computability.Halting
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Verification Asymmetry (the needle and the haystack) — The needle and the haystack: checking a certificate is computable, searching for one is not. -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

theorem certificate_check_computable :
    Computable (fun p : (ℕ × Nat.Partrec.Code) × ℕ => Nat.Partrec.Code.evaln p.1.1 p.1.2 p.2) :=
  Nat.Partrec.Code.primrec_evaln.to_comp

theorem certificate_search_uncomputable (n : ℕ) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) :=
  ComputablePred.halting_problem n

theorem certificate_iff_halts (c : Nat.Partrec.Code) (n : ℕ) :
    (Nat.Partrec.Code.eval c n).Dom ↔ ∃ k x, x ∈ Nat.Partrec.Code.evaln k c n := by
  constructor
  · intro hd
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    exact ⟨k, x, hk⟩
  · rintro ⟨k, x, hx⟩
    exact Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound hx⟩

theorem export_equivalence_undecidable (c₀ : Nat.Partrec.Code)
    (hne : ∃ c, Nat.Partrec.Code.eval c ≠ Nat.Partrec.Code.eval c₀) :
    ¬ ComputablePred (fun c : Nat.Partrec.Code =>
        Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c₀) := by
  intro hC
  have H : ∀ cf cg, Nat.Partrec.Code.eval cf = Nat.Partrec.Code.eval cg →
      (cf ∈ {c | Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c₀} ↔
        cg ∈ {c | Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c₀}) := by
    intro cf cg hfg
    simp only [Set.mem_setOf_eq, hfg]
  rcases (ComputablePred.rice₂ _ H).mp hC with h | h
  · have h0 : c₀ ∈ {c | Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c₀} := by simp
    rw [h] at h0
    simp at h0
  · obtain ⟨c, hc⟩ := hne
    apply hc
    have h1 : c ∈ {c | Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c₀} := by
      rw [h]; exact Set.mem_univ c
    exact h1

def FuelBoundedAgree (S : Finset ℕ) (k : ℕ) (c c' : Nat.Partrec.Code) : Prop :=
  ∀ n ∈ S, Nat.Partrec.Code.evaln k c n = Nat.Partrec.Code.evaln k c' n

instance instDecidableFuelBoundedAgree (S : Finset ℕ) (k : ℕ) (c c' : Nat.Partrec.Code) :
    Decidable (FuelBoundedAgree S k c c') := by
  unfold FuelBoundedAgree; infer_instance

theorem fuelBoundedAgree_refl (S : Finset ℕ) (k : ℕ) (c : Nat.Partrec.Code) :
    FuelBoundedAgree S k c c :=
  fun _ _ => rfl

theorem fuelBoundedAgree_of_fuel_zero (S : Finset ℕ) (c c' : Nat.Partrec.Code) :
    FuelBoundedAgree S 0 c c' := by
  intro n _
  simp [Nat.Partrec.Code.evaln]

theorem eval_eq_of_forall_fuelBoundedAgree (c c' : Nat.Partrec.Code)
    (h : ∀ (S : Finset ℕ) (k : ℕ), FuelBoundedAgree S k c c') :
    Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval c' := by
  funext n
  have hk : ∀ k, Nat.Partrec.Code.evaln k c n = Nat.Partrec.Code.evaln k c' n :=
    fun k => h {n} k n (Finset.mem_singleton_self n)
  ext x
  rw [Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete]
  simp only [hk]

theorem verification_asymmetry :
    Computable (fun p : (ℕ × Nat.Partrec.Code) × ℕ => Nat.Partrec.Code.evaln p.1.1 p.1.2 p.2) ∧
    ∀ n, ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) :=
  ⟨certificate_check_computable, certificate_search_uncomputable⟩

example : (Nat.Partrec.Code.eval Nat.Partrec.Code.zero 0).Dom :=
  (certificate_iff_halts _ _).mpr ⟨1, 0, by simp [Nat.Partrec.Code.evaln]⟩

example : (Nat.Partrec.Code.eval Nat.Partrec.Code.zero 0).Dom := trivial

example : Nat.Partrec.Code.evaln 0 Nat.Partrec.Code.zero 0 = none := by
  simp [Nat.Partrec.Code.evaln]

example : FuelBoundedAgree {0, 1, 2} 3 Nat.Partrec.Code.zero Nat.Partrec.Code.zero :=
  fuelBoundedAgree_refl _ _ _

example : FuelBoundedAgree {0, 1, 2} 3 Nat.Partrec.Code.zero
    (Nat.Partrec.Code.comp Nat.Partrec.Code.zero Nat.Partrec.Code.zero) := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;> simp [Nat.Partrec.Code.evaln]

example : ¬ FuelBoundedAgree {0, 1, 2} 3 Nat.Partrec.Code.zero Nat.Partrec.Code.succ := by
  intro h
  have h0 := h 0 (by simp)
  simp [Nat.Partrec.Code.evaln] at h0

example : ¬ ComputablePred (fun c : Nat.Partrec.Code =>
    Nat.Partrec.Code.eval c = Nat.Partrec.Code.eval Nat.Partrec.Code.zero) :=
  export_equivalence_undecidable Nat.Partrec.Code.zero ⟨Nat.Partrec.Code.succ, by
    intro h
    have h0 : Part.some (1 : ℕ) = Part.some 0 := congrFun h 0
    exact one_ne_zero (Part.some_inj.mp h0)⟩

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry certificate_check_computable
assert_no_sorry certificate_search_uncomputable
assert_no_sorry certificate_iff_halts
assert_no_sorry export_equivalence_undecidable
assert_no_sorry fuelBoundedAgree_refl
assert_no_sorry fuelBoundedAgree_of_fuel_zero
assert_no_sorry eval_eq_of_forall_fuelBoundedAgree
assert_no_sorry verification_asymmetry
assert_pure_kernel certificate_check_computable
assert_pure_kernel certificate_search_uncomputable
assert_pure_kernel certificate_iff_halts
assert_pure_kernel export_equivalence_undecidable
assert_pure_kernel fuelBoundedAgree_refl
assert_pure_kernel fuelBoundedAgree_of_fuel_zero
assert_pure_kernel eval_eq_of_forall_fuelBoundedAgree
assert_pure_kernel verification_asymmetry
end PhysProof.Interpretability
