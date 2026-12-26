import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.UpperLower.Hom
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Rideout-Sorkin Classification — Growth laws for finite causal sets with positive probabilities that obey label invariance, order independence, Bell causality, and the sum rule are exactly those given by positive couplings. -/

open scoped BigOperators Classical

namespace PhysProof.Pregeometry.SequentialGrowth

variable {P : Type} [PartialOrder P]

def Extend (_ : LowerSet P) : Type := Option P

instance (S : LowerSet P) : PartialOrder (Extend S) where
  le x y := match x, y with
    | some a, some b => a ≤ b
    | some a, none => a ∈ S
    | none, some _ => False
    | none, none => True
  le_refl x := by cases x <;> simp
  le_trans x y z := by
    rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;> simp
    · exact fun h hb => S.lower h hb
    · exact fun h h' => le_trans h h'
  le_antisymm x y hxy hyx := by
    rcases x with _ | a <;> rcases y with _ | b
    · rfl
    · exact hxy.elim
    · exact hyx.elim
    · exact congrArg some (le_antisymm (show a ≤ b from hxy) (show b ≤ a from hyx))

instance [Finite P] (S : LowerSet P) : Finite (Extend S) := inferInstanceAs (Finite (Option P))

def liftOld (S T : LowerSet P) : LowerSet (Extend S) where
  carrier := {x | ∃ a ∈ T, x = some a}
  lower' := by
    rintro x y hyx ⟨a, ha, rfl⟩
    rcases y with _ | b
    · exact hyx.elim
    · exact ⟨b, T.lower hyx ha, rfl⟩

def restrict (U S : LowerSet P) : LowerSet U where
  carrier := {x | (x : P) ∈ S}
  lower' := fun _ _ h hx => S.lower h hx

structure GrowthLaw where
  prob : ∀ (P : Type) [PartialOrder P] [Finite P], LowerSet P → ℝ
  prob_pos : ∀ (P : Type) [PartialOrder P] [Finite P] (S : LowerSet P), 0 < prob P S
  sum_eq_one : ∀ (P : Type) [PartialOrder P] [Finite P], ∑ᶠ S : LowerSet P, prob P S = 1
  prob_map : ∀ (P Q : Type) [PartialOrder P] [Finite P] [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (S : LowerSet P), prob Q (LowerSet.map e S) = prob P S
  order_independent : ∀ (P : Type) [PartialOrder P] [Finite P] (S T : LowerSet P),
    prob P S * prob (Extend S) (liftOld S T) = prob P T * prob (Extend T) (liftOld T S)
  bell_causality : ∀ (P : Type) [PartialOrder P] [Finite P] (S T : LowerSet P),
    prob P S * prob ↥(S ⊔ T) (restrict (S ⊔ T) T) =
      prob P T * prob ↥(S ⊔ T) (restrict (S ⊔ T) S)

noncomputable def pastWeight (t : ℕ → ℝ) (P : Type) [PartialOrder P] (S : LowerSet P) : ℝ :=
  ∑ᶠ A : {A : Set P // lowerClosure A = S}, t A.1.ncard

noncomputable def totalWeight (t : ℕ → ℝ) (P : Type) : ℝ :=
  ∑ᶠ A : Set P, t A.ncard

omit [PartialOrder P] in
theorem totalWeight_eq_sum_choose [Finite P] (t : ℕ → ℝ) :
    totalWeight t P = ∑ k ∈ Finset.range (Nat.card P + 1), (Nat.card P).choose k * t k := by
  have : Fintype P := Fintype.ofFinite P
  let e : Finset P ≃ Set P :=
    { toFun := fun s => (s : Set P)
      invFun := fun s => s.toFinset
      left_inv := fun s => by ext x; simp
      right_inv := fun s => by ext x; simp }
  rw [totalWeight, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  have hpow : (Finset.univ : Finset (Finset P)) = (Finset.univ : Finset P).powerset := by
    ext s; simp
  change ∑ s ∈ (Finset.univ : Finset (Finset P)), t (s : Set P).ncard = _
  rw [hpow]
  simp_rw [Set.ncard_coe_finset]
  rw [Finset.sum_powerset_apply_card t]
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

private lemma exists_maximal_ge_of_mem [Finite P] (S : LowerSet P) {x : P} (hx : x ∈ S) :
    ∃ m, Maximal (· ∈ S) m ∧ x ≤ m := by
  have : Fintype P := Fintype.ofFinite P
  let s : Finset P := Finset.univ.filter (fun y => y ∈ S ∧ x ≤ y)
  have hs : s.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, le_rfl⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s (fun y => (Finset.univ.filter (· ≤ y)).card) hs
  rw [Finset.mem_filter] at hm
  refine ⟨m, maximal_iff.mpr ⟨hm.2.1, fun y hy hmy => le_antisymm hmy ?_⟩, hm.2.2⟩
  have hy_s : y ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hm.2.2.trans hmy⟩
  have hsub : Finset.univ.filter (· ≤ m) ⊆ Finset.univ.filter (· ≤ y) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, hz.2.trans hmy⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (hmax y hy_s)
  have hy_mem : y ∈ Finset.univ.filter (· ≤ y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [← heq, Finset.mem_filter] at hy_mem
  exact hy_mem.2

private lemma lowerClosure_eq_iff [Finite P] (S : LowerSet P) (A : Set P) :
    lowerClosure A = S ↔ {x | Maximal (· ∈ S) x} ⊆ A ∧ A ⊆ (S : Set P) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxS : x ∈ lowerClosure A := h.symm ▸ (maximal_iff.mp hx).1
      rcases hxS with ⟨a, haA, hxa⟩
      have haS : a ∈ S := h ▸ subset_lowerClosure haA
      have heq : x = a := (maximal_iff.mp hx).2 haS hxa
      rwa [heq]
    · rw [← h]
      exact subset_lowerClosure
  · rintro ⟨hM, hAS⟩
    apply le_antisymm
    · exact lowerClosure_le.mpr hAS
    · intro x hxS
      obtain ⟨m, hm, hxm⟩ := exists_maximal_ge_of_mem S hxS
      exact ⟨m, hM hm, hxm⟩

theorem pastWeight_eq_sum_choose [Finite P] (t : ℕ → ℝ) (S : LowerSet P) :
    pastWeight t P S =
      ∑ k ∈ Finset.Icc {x | Maximal (· ∈ S) x}.ncard (S : Set P).ncard,
        ((S : Set P).ncard - {x | Maximal (· ∈ S) x}.ncard).choose
          (k - {x | Maximal (· ∈ S) x}.ncard) * t k := by
  have : Fintype P := Fintype.ofFinite P
  set M : Set P := {x | Maximal (· ∈ S) x}
  have hMS : M ⊆ (S : Set P) := fun x hx => (maximal_iff.mp hx).1
  let mFin : Finset P := M.toFinset
  let rFin : Finset P := ((S : Set P) \ M).toFinset
  have hmCard : mFin.card = M.ncard := (Set.ncard_eq_toFinset_card' M).symm
  have hrCard : rFin.card = (S : Set P).ncard - M.ncard := by
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_sdiff' hMS]
  have hMleS : M.ncard ≤ (S : Set P).ncard := Set.ncard_le_ncard hMS
  have hdisj : ∀ B ∈ rFin.powerset, Disjoint mFin B := by
    intro B hB
    rw [Finset.disjoint_left]
    intro x hxM hxB
    have hxR : x ∈ rFin := Finset.mem_powerset.mp hB hxB
    simp [mFin, rFin] at hxM hxR
    exact hxR.2 hxM
  let e : {B : Finset P // B ∈ rFin.powerset} ≃ {A : Set P // lowerClosure A = S} :=
    { toFun := fun B =>
        ⟨((mFin ∪ B.1 : Finset P) : Set P), (lowerClosure_eq_iff S _).mpr ⟨
          fun x hx => Finset.mem_coe.mpr (Finset.mem_union_left _ (Set.mem_toFinset.mpr hx)),
          fun x hx => by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mFin,
              Set.mem_toFinset] at hx
            rcases hx with hxM | hxB
            · exact hMS hxM
            · have hxR : x ∈ rFin := Finset.mem_powerset.mp B.2 hxB
              simp [rFin] at hxR
              exact hxR.1⟩⟩
      invFun := fun A =>
        ⟨A.1.toFinset \ mFin, Finset.mem_powerset.mpr fun x hx => by
          have hA := (lowerClosure_eq_iff S A.1).mp A.2
          simp only [Finset.mem_sdiff, Set.mem_toFinset, mFin, rFin, Set.mem_sdiff] at hx ⊢
          exact ⟨hA.2 hx.1, hx.2⟩⟩
      left_inv := fun B => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_coe, Finset.mem_union]
        constructor
        · rintro ⟨hxM | hxB, hnxM⟩
          · exact (hnxM hxM).elim
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, Finset.disjoint_right.mp (hdisj B.1 B.2) hxB⟩
      right_inv := fun A => by
        apply Subtype.ext
        ext x
        have hA := (lowerClosure_eq_iff S A.1).mp A.2
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, Set.mem_toFinset]
        have hxM_iff : x ∈ mFin ↔ x ∈ M := Set.mem_toFinset
        constructor
        · rintro (hxM | ⟨hxA, _⟩)
          · exact hA.1 (hxM_iff.mp hxM)
          · exact hxA
        · intro hxA
          by_cases hxM : x ∈ mFin
          · exact Or.inl hxM
          · exact Or.inr ⟨hxA, hxM⟩ }
  rw [pastWeight, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  have hcard : ∀ B : {B : Finset P // B ∈ rFin.powerset},
      (e B).1.ncard = M.ncard + B.1.card := fun B => by
    change ((mFin ∪ B.1 : Finset P) : Set P).ncard = M.ncard + B.1.card
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdisj B.1 B.2), hmCard]
  simp_rw [hcard]
  rw [Finset.sum_coe_sort_eq_attach,
    Finset.sum_attach rFin.powerset (fun B => t (M.ncard + B.card)),
    Finset.sum_powerset_apply_card (fun j => t (M.ncard + j))]
  simp_rw [nsmul_eq_mul, hrCard]
  refine Finset.sum_nbij' (fun j => M.ncard + j) (fun k => k - M.ncard) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j _
    rw [Nat.add_sub_cancel_left]

private lemma totalWeight_eq_of_card_eq {P Q : Type} [Finite P] [Finite Q] (t : ℕ → ℝ)
    (h : Nat.card P = Nat.card Q) :
    totalWeight t P = totalWeight t Q := by
  let _ : PartialOrder P :=
    { le := (· = ·), le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans,
      le_antisymm := fun _ _ h _ => h }
  let _ : PartialOrder Q :=
    { le := (· = ·), le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans,
      le_antisymm := fun _ _ h _ => h }
  simp [totalWeight_eq_sum_choose, h]

private lemma totalWeight_pos {P : Type} [Finite P] (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    0 < totalWeight t P :=
  finsum_pos (fun _ => (ht _).le) ⟨∅, ht _⟩ (Set.toFinite _)

private lemma pastWeight_pos [Finite P] (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (S : LowerSet P) :
    0 < pastWeight t P S :=
  finsum_pos (fun _ => (ht _).le) ⟨⟨(S : Set P), LowerSet.lowerClosure S⟩, ht _⟩ (Set.toFinite _)

private lemma finsum_pastWeight [Finite P] (t : ℕ → ℝ) :
    ∑ᶠ S : LowerSet P, pastWeight t P S = totalWeight t P := by
  have : Finite (LowerSet P) :=
    Finite.of_injective ((↑) : LowerSet P → Set P) SetLike.coe_injective
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (LowerSet P) := Fintype.ofFinite _
  have : Fintype (Set P) := Fintype.ofFinite _
  simp only [pastWeight, totalWeight, finsum_eq_sum_of_fintype]
  let e : (Σ S : LowerSet P, {A : Set P // lowerClosure A = S}) ≃ Set P :=
    { toFun := fun x => x.2.1
      invFun := fun A => ⟨lowerClosure A, ⟨A, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩⟩ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.sum_sigma' (fun (_ : LowerSet P) (A : {A : Set P // lowerClosure A = _}) =>
    t A.1.ncard)).symm.trans (Fintype.sum_equiv e _ _ (fun _ => rfl))

private lemma pastWeight_map {Q : Type} [PartialOrder Q] (t : ℕ → ℝ) (e : P ≃o Q)
    (S : LowerSet P) :
    pastWeight t Q (LowerSet.map e S) = pastWeight t P S := by
  let φ : {A : Set P // lowerClosure A = S} ≃ {B : Set Q // lowerClosure B = LowerSet.map e S} :=
    { toFun := fun A => ⟨e '' A.1, by rw [lowerClosure_image, A.2]⟩
      invFun := fun B => ⟨e.symm '' B.1, by
        rw [lowerClosure_image, B.2, ← LowerSet.symm_map, OrderIso.symm_apply_apply]⟩
      left_inv := fun A => by
        apply Subtype.ext
        ext x
        simp
      right_inv := fun B => by
        apply Subtype.ext
        ext y
        simp }
  rw [pastWeight, pastWeight, ← finsum_comp_equiv φ]
  exact finsum_congr fun A => congrArg t (Set.ncard_image_of_injective A.1 e.injective)

private lemma totalWeight_map {P Q : Type} (t : ℕ → ℝ) (e : P ≃ Q) :
    totalWeight t Q = totalWeight t P := by
  let φ : Set P ≃ Set Q :=
    { toFun := fun A => e '' A
      invFun := fun B => e.symm '' B
      left_inv := fun A => by ext x; simp
      right_inv := fun B => by ext y; simp }
  rw [totalWeight, totalWeight, ← finsum_comp_equiv φ]
  exact finsum_congr fun A => congrArg t (Set.ncard_image_of_injective A e.injective)

private lemma pastWeight_extend_liftOld (t : ℕ → ℝ) (S T : LowerSet P) :
    pastWeight t (Extend S) (liftOld S T) = pastWeight t P T := by
  let φ : {A : Set P // lowerClosure A = T} ≃
      {B : Set (Extend S) // lowerClosure B = liftOld S T} :=
    { toFun := fun A =>
        ⟨(some : P → Extend S) '' A.1, by
          ext x
          cases x with
          | none =>
            constructor
            · rintro ⟨_, ⟨a, _, rfl⟩, hle⟩
              exact hle.elim
            · rintro ⟨a, _, h⟩
              cases h
          | some b =>
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, hle⟩
              have hb : b ∈ lowerClosure A.1 := ⟨a, ha, hle⟩
              rw [A.2] at hb
              exact ⟨b, hb, rfl⟩
            · rintro ⟨a, ha, h⟩
              cases h
              rw [← A.2] at ha
              rcases ha with ⟨c, hc, hbc⟩
              exact ⟨some c, ⟨c, hc, rfl⟩, hbc⟩⟩
      invFun := fun B =>
        ⟨(some : P → Extend S) ⁻¹' B.1, by
          have hnone : (none : Extend S) ∉ B.1 := by
            intro h
            have h' : (none : Extend S) ∈ liftOld S T := B.2 ▸ subset_lowerClosure h
            rcases h' with ⟨a, _, ha⟩
            cases ha
          ext b
          constructor
          · rintro ⟨a, ha, hba⟩
            have hb : (some b : Extend S) ∈ liftOld S T := by
              rw [← B.2]
              exact ⟨some a, ha, hba⟩
            rcases hb with ⟨c, hc, h⟩
            cases h
            exact hc
          · intro hb
            have hb' : (some b : Extend S) ∈ lowerClosure B.1 := by
              rw [B.2]
              exact ⟨b, hb, rfl⟩
            rcases hb' with ⟨y, hy, hby⟩
            cases y with
            | none => exact (hnone hy).elim
            | some a => exact ⟨a, hy, hby⟩⟩
      left_inv := fun A => Subtype.ext (Set.preimage_image_eq A.1 (Option.some_injective P))
      right_inv := fun B => by
        have hnone : (none : Extend S) ∉ B.1 := by
          intro h
          have h' : (none : Extend S) ∈ liftOld S T := B.2 ▸ subset_lowerClosure h
          rcases h' with ⟨a, _, ha⟩
          cases ha
        apply Subtype.ext
        ext x
        cases x with
        | none =>
          constructor
          · rintro ⟨a, _, ha⟩; cases ha
          · exact fun h => (hnone h).elim
        | some a =>
          constructor
          · rintro ⟨b, hb, hba⟩; cases hba; exact hb
          · exact fun ha => ⟨a, ha, rfl⟩ }
  rw [pastWeight, pastWeight, ← finsum_comp_equiv φ]
  exact finsum_congr fun A => congrArg t (Set.ncard_image_of_injective A.1 (Option.some_injective P))

private lemma pastWeight_restrict (t : ℕ → ℝ) {U S : LowerSet P} (hSU : S ≤ U) :
    pastWeight t ↥U (restrict U S) = pastWeight t P S := by
  let φ : {A : Set ↥U // lowerClosure A = restrict U S} ≃
      {B : Set P // lowerClosure B = S} :=
    { toFun := fun A =>
        ⟨Subtype.val '' A.1, by
          ext p
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, hpx⟩
            have hpU : p ∈ U := U.lower hpx x.2
            have hp : (⟨p, hpU⟩ : ↥U) ∈ restrict U S := by
              rw [← A.2]
              exact ⟨x, hx, hpx⟩
            exact hp
          · intro hpS
            have hp : (⟨p, hSU hpS⟩ : ↥U) ∈ lowerClosure A.1 := by
              rw [A.2]
              exact hpS
            rcases hp with ⟨x, hx, hpx⟩
            exact ⟨x.1, ⟨x, hx, rfl⟩, hpx⟩⟩
      invFun := fun B =>
        ⟨Subtype.val ⁻¹' B.1, by
          have hBU : B.1 ⊆ (U : Set P) := (B.2 ▸ subset_lowerClosure).trans hSU
          ext x
          constructor
          · rintro ⟨y, hy, hxy⟩
            have hx : x.1 ∈ lowerClosure B.1 := ⟨y.1, hy, hxy⟩
            rwa [B.2] at hx
          · intro hxS
            rw [← B.2] at hxS
            rcases hxS with ⟨b, hb, hxb⟩
            exact ⟨⟨b, hBU hb⟩, hb, hxb⟩⟩
      left_inv := fun A => Subtype.ext (Set.preimage_image_eq A.1 Subtype.val_injective)
      right_inv := fun B => by
        have hBU : B.1 ⊆ (U : Set P) := (B.2 ▸ subset_lowerClosure).trans hSU
        apply Subtype.ext
        ext p
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨a, _, haB, hap⟩ => hap ▸ haB, fun hpB => ⟨p, hBU hpB, hpB, rfl⟩⟩ }
  rw [pastWeight, pastWeight, ← finsum_comp_equiv φ]
  exact finsum_congr fun A => congrArg t (Set.ncard_image_of_injective A.1 Subtype.val_injective).symm

theorem exists_growthLaw (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) :
    ∃ law : GrowthLaw, ∀ (P : Type) [PartialOrder P] [Finite P] (S : LowerSet P),
      law.prob P S = pastWeight t P S / totalWeight t P := by
  refine ⟨{
    prob := fun P _ _ S => pastWeight t P S / totalWeight t P
    prob_pos := fun P _ _ S => div_pos (pastWeight_pos t ht S) (totalWeight_pos t ht)
    sum_eq_one := fun P _ _ => by
      simp_rw [div_eq_mul_inv]
      rw [← finsum_mul, finsum_pastWeight, mul_inv_cancel₀ (totalWeight_pos (P := P) t ht).ne']
    prob_map := fun P Q _ _ _ _ e S => by
      rw [pastWeight_map, totalWeight_map t e.toEquiv]
    order_independent := fun P _ _ S T => by
      rw [pastWeight_extend_liftOld, pastWeight_extend_liftOld]
      change (pastWeight t P S / totalWeight t P) *
          (pastWeight t P T / totalWeight t (Option P)) =
        (pastWeight t P T / totalWeight t P) *
          (pastWeight t P S / totalWeight t (Option P))
      ring
    bell_causality := fun P _ _ S T => by
      rw [pastWeight_restrict t le_sup_right, pastWeight_restrict t le_sup_left]
      ring
  }, fun _ _ _ _ => rfl⟩

private structure Discrete (n : ℕ) : Type where
  val : Fin n

private def Discrete.equivFin (n : ℕ) : Discrete n ≃ Fin n where
  toFun := Discrete.val
  invFun := Discrete.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) : PartialOrder (Discrete n) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private instance (n : ℕ) : Finite (Discrete n) :=
  Finite.of_equiv (Fin n) (Discrete.equivFin n).symm

private lemma card_discrete (n : ℕ) : Nat.card (Discrete n) = n := by
  rw [Nat.card_congr (Discrete.equivFin n), Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def orderIsoDiscrete [Finite P] (hdisc : ∀ x y : P, x ≤ y → x = y) :
    P ≃o Discrete (Nat.card P) := by
  haveI : Fintype P := Fintype.ofFinite P
  let e : P ≃ Discrete (Nat.card P) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).trans (Discrete.equivFin _).symm
  exact
    { toEquiv := e
      map_rel_iff' := fun {a b} => by
        change e a = e b ↔ a ≤ b
        rw [e.injective.eq_iff]
        exact ⟨fun h => h ▸ le_rfl, hdisc a b⟩ }

private lemma lowerClosure_discrete {n : ℕ} (A : Set (Discrete n)) :
    (lowerClosure A : Set (Discrete n)) = A := by
  ext x
  simp only [SetLike.mem_coe, mem_lowerClosure]
  exact ⟨fun ⟨a, ha, hxa⟩ => (show x = a from hxa) ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩

private lemma pastWeight_discrete (t : ℕ → ℝ) (n : ℕ) (S : LowerSet (Discrete n)) :
    pastWeight t (Discrete n) S = t (S : Set (Discrete n)).ncard := by
  rw [pastWeight]
  refine finsum_eq_single _
    (⟨(S : Set (Discrete n)), LowerSet.lowerClosure S⟩ : {A : Set (Discrete n) // lowerClosure A = S})
    fun A hne => ?_
  exfalso
  apply hne
  apply Subtype.ext
  have h1 := congrArg ((↑) : LowerSet (Discrete n) → Set (Discrete n)) A.2
  rw [lowerClosure_discrete] at h1
  exact h1

private lemma pastWeight_discrete_top (t : ℕ → ℝ) (n : ℕ) :
    pastWeight t (Discrete n) ⊤ = t n := by
  rw [pastWeight_discrete, LowerSet.coe_top, Set.ncard_univ, card_discrete]

private lemma pastWeight_discrete_bot (t : ℕ → ℝ) (n : ℕ) :
    pastWeight t (Discrete n) ⊥ = t 0 := by
  rw [pastWeight_discrete, LowerSet.coe_bot, Set.ncard_empty]

private lemma GrowthLaw.prob_top_congr (law : GrowthLaw) {P Q : Type} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (e : P ≃o Q) :
    law.prob Q ⊤ = law.prob P ⊤ := by
  have h : LowerSet.map e (⊤ : LowerSet P) = ⊤ := by ext y; simp
  rw [← h, law.prob_map]

private lemma GrowthLaw.prob_bot_congr (law : GrowthLaw) {P Q : Type} [PartialOrder P] [Finite P]
    [PartialOrder Q] [Finite Q] (e : P ≃o Q) :
    law.prob Q ⊥ = law.prob P ⊥ := by
  have h : LowerSet.map e (⊥ : LowerSet P) = ⊥ := by ext y; simp
  rw [← h, law.prob_map]

private noncomputable def coupling (law : GrowthLaw) (n : ℕ) : ℝ :=
  law.prob (Discrete n) ⊤ / law.prob (Discrete n) ⊥

private lemma coupling_zero (law : GrowthLaw) : coupling law 0 = 1 := by
  unfold coupling
  have h : (⊤ : LowerSet (Discrete 0)) = ⊥ := by
    ext x
    exact x.val.elim0
  rw [h, div_self (law.prob_pos _ _).ne']

private lemma coupling_pos (law : GrowthLaw) (n : ℕ) : 0 < coupling law n :=
  div_pos (law.prob_pos _ _) (law.prob_pos _ _)

private lemma GrowthLaw.prob_div_bot_eq (law : GrowthLaw) {P : Type} [PartialOrder P] [Finite P]
    (S : LowerSet P) :
    law.prob P S / law.prob P ⊥ = law.prob ↥S ⊤ / law.prob ↥S ⊥ := by
  have hbell := law.bell_causality P S ⊥
  let e : ↥(S ⊔ ⊥) ≃o ↥S :=
    { toFun := fun x => ⟨x.1, by simpa using x.2⟩
      invFun := fun x => ⟨x.1, by simp [x.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hbot : LowerSet.map e (restrict (S ⊔ ⊥) ⊥) = ⊥ := by
    ext x
    exact ⟨fun ⟨_, hy, _⟩ => hy, False.elim⟩
  have htop : LowerSet.map e (restrict (S ⊔ ⊥) S) = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm x, x.2, rfl⟩⟩
  have h1 : law.prob ↥(S ⊔ ⊥) (restrict (S ⊔ ⊥) ⊥) = law.prob ↥S ⊥ := by
    rw [← hbot, law.prob_map]
  have h2 : law.prob ↥(S ⊔ ⊥) (restrict (S ⊔ ⊥) S) = law.prob ↥S ⊤ := by
    rw [← htop, law.prob_map]
  rw [h1, h2] at hbell
  have hp1 : law.prob P ⊥ ≠ 0 := (law.prob_pos P ⊥).ne'
  have hp2 : law.prob ↥S ⊥ ≠ 0 := (law.prob_pos ↥S ⊥).ne'
  rw [div_eq_div_iff hp1 hp2, hbell, mul_comm]

private lemma GrowthLaw.prob_extend_bot (law : GrowthLaw) {P : Type} [PartialOrder P] [Finite P]
    (S : LowerSet P) :
    law.prob (Extend S) ⊥ = law.prob (Extend (⊥ : LowerSet P)) ⊥ := by
  have hoi := law.order_independent P S ⊥
  have hliftBot : liftOld S (⊥ : LowerSet P) = ⊥ := by
    ext x
    simp [liftOld]
  rw [hliftBot] at hoi
  let e : ↥S ≃o ↥(liftOld (⊥ : LowerSet P) S) :=
    { toFun := fun x => ⟨some x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun ⟨y, hy⟩ =>
        match y, hy with
        | some a, hy => ⟨a, by rcases hy with ⟨b, hb, h⟩; cases h; exact hb⟩
        | none, hy => absurd hy (by rintro ⟨a, _, h⟩; cases h)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨y, hy⟩ => by
        cases y with
        | none => exact absurd hy (by rintro ⟨a, _, h⟩; cases h)
        | some a => rfl
      map_rel_iff' := Iff.rfl }
  have h1 := law.prob_div_bot_eq (P := Extend (⊥ : LowerSet P)) (liftOld (⊥ : LowerSet P) S)
  rw [law.prob_top_congr e, law.prob_bot_congr e, ← law.prob_div_bot_eq S] at h1
  have hp1 : law.prob (Extend (⊥ : LowerSet P)) ⊥ ≠ 0 := (law.prob_pos _ _).ne'
  have hp2 : law.prob P ⊥ ≠ 0 := (law.prob_pos _ _).ne'
  have hp3 : law.prob P S ≠ 0 := (law.prob_pos _ _).ne'
  rw [div_eq_div_iff hp1 hp2] at h1
  have hmul : law.prob P S * law.prob (Extend S) ⊥ =
      law.prob P S * law.prob (Extend (⊥ : LowerSet P)) ⊥ := by
    rw [hoi, mul_comm (law.prob P ⊥), h1]
  exact mul_left_cancel₀ hp3 hmul

private noncomputable def strictRelCount (P : Type) [PartialOrder P] : ℕ :=
  ({p : P × P | p.1 < p.2}).ncard

private lemma GrowthLaw.prob_bot_eq_discrete (law : GrowthLaw) :
    ∀ (k : ℕ) (P : Type) [PartialOrder P] [Finite P],
      strictRelCount P = k → law.prob P ⊥ = law.prob (Discrete (Nat.card P)) ⊥ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P _ _ hk
    by_cases h0 : k = 0
    · have hempty : ({p : P × P | p.1 < p.2} : Set (P × P)) = ∅ := by
        rw [← Set.ncard_eq_zero]
        exact hk.trans h0
      have hdisc : ∀ x y : P, x ≤ y → x = y := by
        intro x y hxy
        by_contra hne
        have hlt : x < y := lt_of_le_of_ne hxy hne
        have hmem : (x, y) ∈ ({p : P × P | p.1 < p.2} : Set (P × P)) := hlt
        rw [hempty] at hmem
        exact hmem
      exact (law.prob_bot_congr (orderIsoDiscrete hdisc)).symm
    · have hpos : 0 < ({p : P × P | p.1 < p.2} : Set (P × P)).ncard := by
        rw [← strictRelCount, hk]
        exact Nat.pos_of_ne_zero h0
      obtain ⟨⟨a, b⟩, hab⟩ := (Set.ncard_pos (s := {p : P × P | p.1 < p.2})).mp hpos
      have hab' : a < b := hab
      obtain ⟨x, hxMax, hbx⟩ :=
        exists_maximal_ge_of_mem (⊤ : LowerSet P) (trivial : b ∈ (⊤ : LowerSet P))
      have hax : a < x := lt_of_lt_of_le hab' hbx
      let Q : Type := {y : P // y ≠ x}
      let S : LowerSet Q :=
        ⟨{y : Q | y.1 < x}, fun y₁ y₂ hle hlt => lt_of_le_of_lt hle hlt⟩
      let e : Extend S ≃o P :=
        { toFun := fun u => match u with
            | none => x
            | some y => y.1
          invFun := fun p => if hp : p = x then none else some ⟨p, hp⟩
          left_inv := fun u => by
            cases u with
            | none => exact dite_eq_left rfl
            | some y => exact dite_eq_right y.2
          right_inv := fun p => by
            by_cases hp : p = x <;> simp [hp]
          map_rel_iff' := fun {u v} => by
            cases u with
            | none =>
              cases v with
              | none => exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
              | some y =>
                change x ≤ y.1 ↔ False
                simp only [iff_false]
                intro hxy
                exact y.2 ((maximal_iff.mp hxMax).2 (trivial : y.1 ∈ (⊤ : LowerSet P)) hxy).symm
            | some y₁ =>
              cases v with
              | none =>
                change y₁.1 ≤ x ↔ y₁.1 < x
                exact ⟨fun h => lt_of_le_of_ne h y₁.2, le_of_lt⟩
              | some y₂ => rfl }
      have hbot1 : law.prob P ⊥ = law.prob (Extend S) ⊥ := law.prob_bot_congr e
      have hbot2 : law.prob (Extend S) ⊥ = law.prob (Extend (⊥ : LowerSet Q)) ⊥ :=
        law.prob_extend_bot S
      let eFun : Extend (⊥ : LowerSet Q) ≃ P := e.toEquiv
      have hcard : Nat.card (Extend (⊥ : LowerSet Q)) = Nat.card P :=
        Nat.card_congr eFun
      have hlt_count : strictRelCount (Extend (⊥ : LowerSet Q)) < k := by
        rw [← hk]
        unfold strictRelCount
        let f : Extend (⊥ : LowerSet Q) × Extend (⊥ : LowerSet Q) → P × P :=
          fun p => (eFun p.1, eFun p.2)
        have hf_inj : Function.Injective f := by
          intro p₁ p₂ h
          ext
          · exact eFun.injective (congrArg Prod.fst h)
          · exact eFun.injective (congrArg Prod.snd h)
        rw [← Set.ncard_image_of_injective _ hf_inj]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨⟨u, v⟩, huv, rfl⟩
          have huv' : u < v := huv
          cases u with
          | none =>
            cases v with
            | none => exact (lt_irrefl _ huv').elim
            | some y => exact (show False from le_of_lt huv').elim
          | some y₁ =>
            cases v with
            | none => exact (show False from le_of_lt huv').elim
            | some y₂ =>
              have h12 := lt_iff_le_not_ge.mp huv'
              exact lt_iff_le_not_ge.mpr ⟨h12.1, h12.2⟩
        · intro heq
          have hmem : (a, x) ∈
              f '' {p : Extend (⊥ : LowerSet Q) × Extend (⊥ : LowerSet Q) | p.1 < p.2} := by
            rw [heq]
            exact hax
          rcases hmem with ⟨⟨u, v⟩, huv, hfx⟩
          have huv' : u < v := huv
          have hv : v = none :=
            eFun.injective (show eFun v = eFun none from congrArg Prod.snd hfx)
          subst hv
          cases u with
          | none => exact (lt_irrefl _ huv').elim
          | some y => exact (show False from le_of_lt huv').elim
      rw [hbot1, hbot2, ih _ hlt_count (Extend (⊥ : LowerSet Q)) rfl, hcard]

private lemma GrowthLaw.totalWeight_mul_prob_bot_discrete (law : GrowthLaw) (n : ℕ) :
    totalWeight (coupling law) (Discrete n) * law.prob (Discrete n) ⊥ = 1 := by
  have hS : ∀ S : LowerSet (Discrete n),
      law.prob (Discrete n) S =
        pastWeight (coupling law) (Discrete n) S * law.prob (Discrete n) ⊥ := by
    intro S
    have h1 := law.prob_div_bot_eq (P := Discrete n) S
    have hdisc : ∀ x y : ↥S, x ≤ y → x = y := fun x y hxy => Subtype.ext hxy
    let e : ↥S ≃o Discrete (Nat.card ↥S) := orderIsoDiscrete hdisc
    rw [← law.prob_top_congr e, ← law.prob_bot_congr e] at h1
    change law.prob (Discrete n) S / law.prob (Discrete n) ⊥ =
      coupling law (S : Set (Discrete n)).ncard at h1
    rw [← pastWeight_discrete (coupling law) n S] at h1
    have hp : law.prob (Discrete n) ⊥ ≠ 0 := (law.prob_pos _ _).ne'
    exact (div_eq_iff hp).mp h1
  calc
    totalWeight (coupling law) (Discrete n) * law.prob (Discrete n) ⊥
      = (∑ᶠ S : LowerSet (Discrete n), pastWeight (coupling law) (Discrete n) S) *
          law.prob (Discrete n) ⊥ := by rw [finsum_pastWeight]
    _ = ∑ᶠ S : LowerSet (Discrete n),
          pastWeight (coupling law) (Discrete n) S * law.prob (Discrete n) ⊥ := finsum_mul _ _
    _ = ∑ᶠ S : LowerSet (Discrete n), law.prob (Discrete n) S :=
          finsum_congr fun S => (hS S).symm
    _ = 1 := law.sum_eq_one (Discrete n)

private lemma GrowthLaw.totalWeight_mul_prob_bot (law : GrowthLaw) {P : Type} [PartialOrder P]
    [Finite P] :
    totalWeight (coupling law) P * law.prob P ⊥ = 1 := by
  rw [law.prob_bot_eq_discrete (strictRelCount P) P rfl,
    totalWeight_eq_of_card_eq (Q := Discrete (Nat.card P)) (coupling law) (card_discrete _).symm]
  exact law.totalWeight_mul_prob_bot_discrete (Nat.card P)

private lemma GrowthLaw.prob_eq_pastWeight_mul_prob_bot (law : GrowthLaw) :
    ∀ (n : ℕ) (P : Type) [PartialOrder P] [Finite P],
      Nat.card P = n → ∀ (S : LowerSet P),
        law.prob P S = pastWeight (coupling law) P S * law.prob P ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ hn
    have hne_top : ∀ S : LowerSet P, S ≠ ⊤ →
        law.prob P S = pastWeight (coupling law) P S * law.prob P ⊥ := by
      intro S hS
      have hlt : Nat.card ↥S < n := by
        rw [← hn]
        change (S : Set P).ncard < Nat.card P
        apply Set.ncard_lt_card
        intro huniv
        apply hS
        exact SetLike.coe_injective huniv
      have hih := ih (Nat.card ↥S) hlt ↥S rfl ⊤
      have htop_restrict : (⊤ : LowerSet ↥S) = restrict S S := by
        ext x
        exact ⟨fun _ => x.2, fun _ => trivial⟩
      have hw : pastWeight (coupling law) ↥S ⊤ = pastWeight (coupling law) P S := by
        rw [htop_restrict, pastWeight_restrict _ le_rfl]
      have hbell := law.prob_div_bot_eq S
      have hpS : law.prob ↥S ⊥ ≠ 0 := (law.prob_pos _ _).ne'
      have hpP : law.prob P ⊥ ≠ 0 := (law.prob_pos _ _).ne'
      rw [hih, hw, mul_div_cancel_right₀ _ hpS] at hbell
      exact (div_eq_iff hpP).mp hbell
    intro S
    by_cases hS : S = ⊤
    · subst hS
      have : Finite (LowerSet P) :=
        Finite.of_injective ((↑) : LowerSet P → Set P) SetLike.coe_injective
      have hsum1 : law.prob P ⊤ + ∑ᶠ (U : LowerSet P) (_ : U ≠ ⊤), law.prob P U = 1 := by
        rw [add_finsum_cond_ne (f := law.prob P) ⊤ (Set.toFinite _), law.sum_eq_one P]
      have hsum2 : pastWeight (coupling law) P ⊤ * law.prob P ⊥ +
          ∑ᶠ (U : LowerSet P) (_ : U ≠ ⊤), pastWeight (coupling law) P U * law.prob P ⊥ = 1 := by
        rw [add_finsum_cond_ne (f := fun U => pastWeight (coupling law) P U * law.prob P ⊥)
          ⊤ (Set.toFinite _), ← finsum_mul, finsum_pastWeight, law.totalWeight_mul_prob_bot]
      have hrest : (∑ᶠ (U : LowerSet P) (_ : U ≠ ⊤), law.prob P U) =
          ∑ᶠ (U : LowerSet P) (_ : U ≠ ⊤), pastWeight (coupling law) P U * law.prob P ⊥ :=
        finsum_congr fun U => finsum_congr fun hU => hne_top U hU
      linarith
    · exact hne_top S hS

theorem GrowthLaw.existsUnique_couplings (law : GrowthLaw) :
    ∃! t : ℕ → ℝ, t 0 = 1 ∧ (∀ n, 0 < t n) ∧
      ∀ (P : Type) [PartialOrder P] [Finite P] (S : LowerSet P),
        law.prob P S = pastWeight t P S / totalWeight t P := by
  refine ⟨coupling law, ⟨coupling_zero law, coupling_pos law, ?_⟩, ?_⟩
  · intro P _ _ S
    have hmul := law.prob_eq_pastWeight_mul_prob_bot (Nat.card P) P rfl S
    have hZ := law.totalWeight_mul_prob_bot (P := P)
    have hZne : totalWeight (coupling law) P ≠ 0 := (totalWeight_pos _ (coupling_pos law)).ne'
    rw [eq_div_iff hZne, hmul, mul_assoc, mul_comm (law.prob P ⊥), hZ, mul_one]
  · rintro t ⟨ht0, htpos, hteq⟩
    funext n
    unfold coupling
    rw [hteq (Discrete n) ⊤, hteq (Discrete n) ⊥,
      pastWeight_discrete_top, pastWeight_discrete_bot, ht0]
    have hZne : totalWeight t (Discrete n) ≠ 0 := (totalWeight_pos t htpos).ne'
    field_simp

end PhysProof.Pregeometry.SequentialGrowth

assert_pure_kernel PhysProof.Pregeometry.SequentialGrowth.totalWeight_eq_sum_choose
assert_pure_kernel PhysProof.Pregeometry.SequentialGrowth.pastWeight_eq_sum_choose
assert_pure_kernel PhysProof.Pregeometry.SequentialGrowth.exists_growthLaw
assert_pure_kernel PhysProof.Pregeometry.SequentialGrowth.GrowthLaw.existsUnique_couplings
