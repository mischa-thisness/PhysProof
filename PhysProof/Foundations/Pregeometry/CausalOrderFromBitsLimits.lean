import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalOrderFromBits

/-! Causal Order from Bits: Limits — Consistency orders two lone events; three can influence each other in a circle even in one situation. If all influences can work at once, consistency with finite reading gives just past-finite orders. -/

namespace PhysProof.Pregeometry.CausalOrderFromBits

open Function Relation

universe u v w

variable {E : Type u} {X : E → Type v} {A : E → Type w} [DecidableEq E]

theorem no_self_influence {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω) (i : E) :
    ¬ Influences ω i i := by
  rintro ⟨a, x, hne⟩
  have hab : update a i x ≠ a := fun hab => hne (by rw [hab])
  obtain ⟨k, hk, hω⟩ := (atMostOneOutcome_iff ω).mp h _ _ hab
  by_cases hki : k = i
  · subst hki
    exact hne hω
  · exact hk (update_of_ne hki _ _)

theorem one_way_in_every_context {ω : ∀ j, (∀ i, A i) → X j} (h : AtMostOneOutcome ω)
    (i j : E) (a : ∀ k, A k) :
    (∀ x y : A i, ω j (update a i x) = ω j (update a i y)) ∨
      ∀ x y : A j, ω i (update a j x) = ω i (update a j y) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, x', hx⟩, y, y', hy⟩ := hcon
  have hself : ∀ (k : E) (b : ∀ k, A k) (z : A k), ω k (update b k z) = ω k b := by
    intro k b z
    by_contra hne
    exact no_self_influence h k ⟨b, z, hne⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hx (by rw [hself, hself])
  have hj : ∀ (p : A i) (q : A j), ω j (update (update a i p) j q) = ω j (update a i p) :=
    fun p q => hself j _ q
  have hi : ∀ (p : A i) (q : A j), ω i (update (update a i p) j q) = ω i (update a j q) := by
    intro p q
    rw [update_comm hij]
    exact hself i _ p
  have hab : update (update a i x) j y ≠ update (update a i x') j y' := by
    intro hab
    refine hx ?_
    rw [← hj x y, ← hj x' y', hab]
  obtain ⟨k, hk, hω⟩ := (atMostOneOutcome_iff ω).mp h _ _ hab
  by_cases hkj : k = j
  · subst hkj
    exact hx (by rw [← hj x y, ← hj x' y', hω])
  · by_cases hki : k = i
    · subst hki
      exact hy (by rw [← hi x y, ← hi x' y', hω])
    · exact hk (by simp [update_of_ne hkj, update_of_ne hki])

theorem two_events_ordered {X A : Fin 2 → Type*} {ω : ∀ j, (∀ i, A i) → X j}
    (h : AtMostOneOutcome ω) : ¬ (Influences ω 0 1 ∧ Influences ω 1 0) := by
  rintro ⟨⟨a, x, hx⟩, b, y, hy⟩
  have hself : ∀ (k : Fin 2) (c d : ∀ k, A k), (∀ l, l ≠ k → c l = d l) → ω k c = ω k d := by
    intro k c d hcd
    by_contra hne
    refine no_self_influence h k ⟨d, c k, ?_⟩
    have hc : update d k (c k) = c := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp
      · rw [update_of_ne hl, hcd l hl]
    rwa [hc]
  let p : ∀ k, A k := Fin.cons (a 0) (Fin.cons (b 1) finZeroElim)
  let q : ∀ k, A k := Fin.cons x (Fin.cons y finZeroElim)
  have h1 : ω 1 p = ω 1 a := hself 1 _ _ fun l hl => by
    fin_cases l
    · rfl
    · exact absurd rfl hl
  have h2 : ω 1 q = ω 1 (update a 0 x) := hself 1 _ _ fun l hl => by
    fin_cases l
    · rfl
    · exact absurd rfl hl
  have h3 : ω 0 p = ω 0 b := hself 0 _ _ fun l hl => by
    fin_cases l
    · exact absurd rfl hl
    · rfl
  have h4 : ω 0 q = ω 0 (update b 1 y) := hself 0 _ _ fun l hl => by
    fin_cases l
    · exact absurd rfl hl
    · rfl
  have hpq : p ≠ q := fun hpq => hx (by rw [← h2, ← h1, hpq])
  obtain ⟨k, -, hω⟩ := (atMostOneOutcome_iff ω).mp h _ _ hpq
  fin_cases k
  · exact hy (by rw [← h4, ← h3]; exact hω.symm)
  · exact hx (by rw [← h2, ← h1]; exact hω.symm)

def circleRule (j : Fin 3) (a : Fin 3 → Bool) : Bool :=
  !a (j + 1) && a (j + 2)

theorem circleRule_consistent :
    Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule := by
  unfold Consistent ExistsUnique circleRule
  decide +kernel

theorem circleRule_influences (i j : Fin 3) :
    Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule i j ↔ i ≠ j := by
  unfold Influences ActiveAt circleRule
  revert i j
  decide +kernel

theorem circleRule_activeAt (j : Fin 3) :
    ActiveAt (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule
      (fun _ => false) (j + 2) j := by
  unfold ActiveAt circleRule
  revert j
  decide +kernel

theorem consistent_with_active_circle :
    ∃ ω : Fin 3 → (Fin 3 → Bool) → Bool,
      Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) ω ∧
        ∃ a, ∀ j, ActiveAt (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) ω a (j + 2) j :=
  ⟨circleRule, circleRule_consistent, _, circleRule_activeAt⟩

theorem circleRule_not_jointlyActive :
    ¬ JointlyActive (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule := fun hact =>
  no_causal_loop circleRule_consistent.atMostOneOutcome hact 0
    (TransGen.head ((circleRule_influences 0 1).mpr (by decide))
      (TransGen.single ((circleRule_influences 1 0).mpr (by decide))))

def andGate (j : Fin 3) (a : Fin 3 → Bool) : Bool :=
  decide (j = 2) && (a 0 && a 1)

theorem andGate_consistent_jointlyActive :
    Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) andGate ∧
      JointlyActive (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) andGate ∧
        Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) andGate 0 2 ∧
          ¬ ActiveAt (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) andGate
            (fun _ => false) 0 2 := by
  unfold Consistent JointlyActive Influences ActiveAt ExistsUnique andGate
  decide +kernel

def selectorSwitch (j : Fin 4) (a : Fin 4 → Bool) : Bool :=
  decide (j = 3) && (if a 0 then a 1 else a 2)

theorem selectorSwitch_influences (i j : Fin 4) :
    Influences (X := fun _ : Fin 4 => Bool) (A := fun _ => Bool) selectorSwitch i j ↔
      i ≠ 3 ∧ j = 3 := by
  unfold Influences ActiveAt selectorSwitch
  revert i j
  decide +kernel

theorem selectorSwitch_not_jointlyActive :
    ¬ JointlyActive (X := fun _ : Fin 4 => Bool) (A := fun _ => Bool) selectorSwitch := by
  rintro ⟨a, ha⟩
  obtain ⟨x, hx⟩ := ha 1 3 ((selectorSwitch_influences 1 3).mpr (by decide))
  obtain ⟨y, hy⟩ := ha 2 3 ((selectorSwitch_influences 2 3).mpr (by decide))
  cases h : a 0 <;> simp [selectorSwitch, h] at hx hy

theorem selectorSwitch_consistent :
    Consistent (X := fun _ : Fin 4 => Bool) (A := fun _ => Bool) selectorSwitch := by
  refine consistent_of_wellFounded
    (fun _ => ⟨Finset.univ, fun a b hab => by rw [funext fun i => hab i (Finset.mem_univ i)]⟩) ?_
  refine Subrelation.wf (r := (· < ·)) (fun {i j} hij => ?_) wellFounded_lt
  obtain ⟨hi, rfl⟩ := (selectorSwitch_influences i j).mp hij
  exact lt_of_le_of_ne (Fin.le_last i) hi

def broadcast (E : Type u) [PartialOrder E] (j : E) (a : E → Bool) : Set.Iio j → Bool :=
  fun i => a i

theorem broadcast_influences [PartialOrder E] (i j : E) :
    Influences (A := fun _ : E => Bool) (broadcast E) i j ↔ i < j := by
  constructor
  · rintro ⟨a, x, hne⟩
    by_contra hij
    refine hne (funext fun k => ?_)
    have hki : (k : E) ≠ i := fun h => hij (h ▸ Set.mem_Iio.mp k.property)
    exact update_of_ne hki _ _
  · intro hij
    refine ⟨fun _ => false, true, fun h => ?_⟩
    simpa [broadcast] using congrFun h ⟨i, hij⟩

theorem broadcast_jointlyActive [PartialOrder E] :
    JointlyActive (A := fun _ : E => Bool) (broadcast E) := by
  refine ⟨fun _ => false, fun i j hij => ⟨true, fun h => ?_⟩⟩
  simpa [broadcast] using congrFun h ⟨i, (broadcast_influences i j).mp hij⟩

omit [DecidableEq E] in
theorem broadcast_readsFinitelyMany [PartialOrder E] (hpast : ∀ e : E, (Set.Iio e).Finite) :
    ReadsFinitelyMany (A := fun _ : E => Bool) (broadcast E) := fun j =>
  ⟨(hpast j).toFinset, fun _ _ hab => funext fun i => hab i (by simp)⟩

theorem exists_jointlyActive_consistent_iff_pastFinite [PartialOrder E] :
    (∃ (X : E → Type u) (ω : ∀ j, (E → Bool) → X j),
      Consistent (A := fun _ => Bool) ω ∧ JointlyActive (A := fun _ => Bool) ω ∧
        ReadsFinitelyMany (A := fun _ => Bool) ω ∧
          ∀ i j, TransGen (Influences (A := fun _ => Bool) ω) i j ↔ i < j) ↔
      ∀ e : E, (Set.Iio e).Finite := by
  constructor
  · rintro ⟨X, ω, hcon, hact, hfin, hlt⟩ e
    refine (finite_past hcon.atMostOneOutcome hact hfin e).subset fun i hi => ?_
    exact (hlt i e).mpr hi
  · intro hpast
    have hR : Influences (A := fun _ : E => Bool) (broadcast E) = (· < ·) :=
      funext₂ fun i j => propext (broadcast_influences i j)
    have hfin := broadcast_readsFinitelyMany hpast
    refine ⟨_, broadcast E, ?_, broadcast_jointlyActive, hfin, fun i j => ?_⟩
    · refine (consistent_iff_pastFinite_order broadcast_jointlyActive hfin).mpr ?_
      rw [hR]
      simp only [transGen_eq_self]
      exact ⟨fun e => lt_irrefl e, hpast⟩
    · rw [hR, transGen_eq_self]

theorem broadcastNat_jointlyActive :
    JointlyActive (A := fun _ : ℕ => Bool) (broadcast ℕ) :=
  broadcast_jointlyActive

theorem broadcastNat_readsFinitelyMany :
    ReadsFinitelyMany (A := fun _ : ℕ => Bool) (broadcast ℕ) :=
  broadcast_readsFinitelyMany Set.finite_Iio

theorem broadcastNat_influences_succ (n : ℕ) :
    Influences (A := fun _ : ℕ => Bool) (broadcast ℕ) n (n + 1) :=
  (broadcast_influences n (n + 1)).mpr n.lt_succ_self

end PhysProof.Pregeometry.CausalOrderFromBits

assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.one_way_in_every_context
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.two_events_ordered
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.consistent_with_active_circle
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.circleRule_not_jointlyActive
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.selectorSwitch_consistent
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.selectorSwitch_not_jointlyActive
assert_pure_kernel PhysProof.Pregeometry.CausalOrderFromBits.andGate_consistent_jointlyActive
assert_pure_kernel
  PhysProof.Pregeometry.CausalOrderFromBits.exists_jointlyActive_consistent_iff_pastFinite
