import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalSetBipartiteCount
import Mathlib.Util.AssertNoSorry
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Relation

/-! Partial Order Counting — Exact small counts, bipartite lower bound, and Hasse reduction. -/

namespace PhysProof.Pregeometry.KleitmanRothschild

open PhysProof.Pregeometry.BipartiteCount

abbrev FinPoset (n : ℕ) : Type :=
  { R : Fin n → Fin n → Prop //
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧ (∀ x y z, R x y → R y z → R x z) }

def partialOrderEquivFinPoset (n : ℕ) : PartialOrder (Fin n) ≃ FinPoset n where
  toFun P := ⟨P.le, P.le_refl, fun _ _ => P.le_antisymm _ _, fun _ _ _ => P.le_trans _ _ _⟩
  invFun R :=
    { le := R.val
      lt := fun a b => R.val a b ∧ ¬ R.val b a
      le_refl := R.property.1
      le_trans := fun a b c => R.property.2.2 a b c
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun a b => R.property.2.1 a b }
  left_inv _ := PartialOrder.ext (fun _ _ => Iff.rfl)
  right_inv _ := Subtype.ext rfl

@[instance_reducible]
noncomputable def partialOrderFintype (n : ℕ) : Fintype (PartialOrder (Fin n)) := by
  classical
  exact Fintype.ofEquiv (FinPoset n) (partialOrderEquivFinPoset n).symm

noncomputable scoped instance instFintypePartialOrder (n : ℕ) : Fintype (PartialOrder (Fin n)) :=
  partialOrderFintype n

noncomputable def partialOrderCount (n : ℕ) : ℕ :=
  Nat.card (PartialOrder (Fin n))

noncomputable def triangleFreeCount (n : ℕ) : ℕ :=
  Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 }

theorem partialOrderCount_eq_fintype_card (n : ℕ) (inst : Fintype (PartialOrder (Fin n))) :
    partialOrderCount n = @Fintype.card (PartialOrder (Fin n)) inst := by
  unfold partialOrderCount
  let _ := inst
  exact Nat.card_eq_fintype_card (α := PartialOrder (Fin n))

theorem partialOrderCount_eq_finPoset_card (n : ℕ) :
    partialOrderCount n = Nat.card (FinPoset n) :=
  Nat.card_congr (partialOrderEquivFinPoset n)

private abbrev BoolPoset (n : ℕ) : Type :=
  { M : Fin n → Fin n → Bool //
    (∀ i, M i i = true) ∧
    (∀ i j, M i j = true → M j i = true → i = j) ∧
    (∀ i j k, M i j = true → M j k = true → M i k = true) }

private noncomputable def finPosetEquivBoolPoset (n : ℕ) : FinPoset n ≃ BoolPoset n := by
  classical
  refine
    { toFun := fun R =>
        ⟨fun i j => decide (R.val i j),
          fun i => decide_eq_true (R.property.1 i),
          fun i j hij hji =>
            R.property.2.1 i j (of_decide_eq_true hij) (of_decide_eq_true hji),
          fun i j k hij hjk =>
            decide_eq_true
              (R.property.2.2 i j k (of_decide_eq_true hij) (of_decide_eq_true hjk))⟩
      invFun := fun M =>
        ⟨fun i j => M.val i j = true,
          fun i => M.property.1 i,
          fun i j hij hji => M.property.2.1 i j hij hji,
          fun i j k hij hjk => M.property.2.2 i j k hij hjk⟩
      left_inv := fun _ => by
        apply Subtype.ext
        funext i j
        exact propext decide_eq_true_iff
      right_inv := fun M => by
        apply Subtype.ext
        funext i j
        cases h : M.val i j <;> simp [h] }

private theorem partialOrderCount_eq_boolPoset_card (n : ℕ) :
    partialOrderCount n = Nat.card (BoolPoset n) :=
  (partialOrderCount_eq_finPoset_card n).trans (Nat.card_congr (finPosetEquivBoolPoset n))

theorem partialOrderCount_zero : partialOrderCount 0 = 1 := by
  rw [partialOrderCount_eq_boolPoset_card]
  have : Unique (BoolPoset 0) :=
    { default :=
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      uniq := fun _ => by
        apply Subtype.ext
        funext i
        exact Fin.elim0 i }
  exact Nat.card_unique

theorem partialOrderCount_one : partialOrderCount 1 = 1 := by
  rw [partialOrderCount_eq_boolPoset_card]
  have : Unique (BoolPoset 1) :=
    { default :=
        ⟨fun _ _ => true, fun _ => rfl, fun i j _ _ => Subsingleton.elim i j,
          fun _ _ _ _ _ => rfl⟩
      uniq := fun M => by
        apply Subtype.ext
        funext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        exact M.property.1 0 }
  exact Nat.card_unique

theorem partialOrderCount_two : partialOrderCount 2 = 3 := by
  rw [partialOrderCount_eq_boolPoset_card]
  let S := { p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true) }
  have e : BoolPoset 2 ≃ S :=
    { toFun := fun M =>
        ⟨(M.val 0 1, M.val 1 0), fun h => by
          have h01 : (0 : Fin 2) = 1 := M.property.2.1 0 1 h.1 h.2
          exact absurd h01 (by decide)⟩
      invFun := fun p =>
        ⟨fun i j => if i = j then true else if i = 0 then p.val.1 else p.val.2,
          fun i => by simp,
          fun i j hij hji => by
            fin_cases i <;> fin_cases j
            · rfl
            · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte,
                one_ne_zero] at hij hji
              exact (p.property ⟨hij, hji⟩).elim
            · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
                zero_ne_one] at hij hji
              exact (p.property ⟨hji, hij⟩).elim
            · rfl,
          fun i j k hij hjk => by
            fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all⟩
      left_inv := fun M => by
        apply Subtype.ext
        funext i j
        fin_cases i <;> fin_cases j
        · simpa using (M.property.1 0).symm
        · simp
        · simp
        · simpa using (M.property.1 1).symm
      right_inv := fun _ => by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private def relOfTriple (t : Fin 3 × Fin 3 × Fin 3) (i j : Fin 3) : Bool :=
  if i = j then true
  else if i = 0 ∧ j = 1 then decide (t.1 = 1)
  else if i = 1 ∧ j = 0 then decide (t.1 = 2)
  else if i = 0 ∧ j = 2 then decide (t.2.1 = 1)
  else if i = 2 ∧ j = 0 then decide (t.2.1 = 2)
  else if i = 1 ∧ j = 2 then decide (t.2.2 = 1)
  else decide (t.2.2 = 2)

private def isTransTriple (t : Fin 3 × Fin 3 × Fin 3) : Bool :=
  decide (∀ i j k : Fin 3,
    relOfTriple t i j = true → relOfTriple t j k = true → relOfTriple t i k = true)

private def tripleCode (a b : Bool) : Fin 3 :=
  if a then 1 else if b then 2 else 0

theorem partialOrderCount_three : partialOrderCount 3 = 19 := by
  rw [partialOrderCount_eq_boolPoset_card]
  let S := { t : Fin 3 × Fin 3 × Fin 3 // isTransTriple t = true }
  have hcode : ∀ a b : Bool, ¬ (a = true ∧ b = true) →
      (decide (tripleCode a b = 1) = a ∧ decide (tripleCode a b = 2) = b) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [tripleCode]
  have e : BoolPoset 3 ≃ S :=
    { toFun := fun M =>
        ⟨(tripleCode (M.val 0 1) (M.val 1 0),
          tripleCode (M.val 0 2) (M.val 2 0),
          tripleCode (M.val 1 2) (M.val 2 1)), by
          have h01 : ¬ (M.val 0 1 = true ∧ M.val 1 0 = true) := fun h =>
            absurd (M.property.2.1 0 1 h.1 h.2) (by decide)
          have h02 : ¬ (M.val 0 2 = true ∧ M.val 2 0 = true) := fun h =>
            absurd (M.property.2.1 0 2 h.1 h.2) (by decide)
          have h12 : ¬ (M.val 1 2 = true ∧ M.val 2 1 = true) := fun h =>
            absurd (M.property.2.1 1 2 h.1 h.2) (by decide)
          have c01 := hcode _ _ h01
          have c02 := hcode _ _ h02
          have c12 := hcode _ _ h12
          have hrel : ∀ i j : Fin 3,
              relOfTriple (tripleCode (M.val 0 1) (M.val 1 0),
                tripleCode (M.val 0 2) (M.val 2 0),
                tripleCode (M.val 1 2) (M.val 2 1)) i j = M.val i j := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [relOfTriple, c01.1, c01.2, c02.1, c02.2, c12.1, c12.2,
                M.property.1 0, M.property.1 1, M.property.1 2]
          unfold isTransTriple
          rw [decide_eq_true_iff]
          intro i j k hij hjk
          rw [hrel] at hij hjk ⊢
          exact M.property.2.2 i j k hij hjk⟩
      invFun := fun t =>
        ⟨relOfTriple t.val,
          fun i => by simp [relOfTriple],
          fun i j hij hji => by
            fin_cases i <;> fin_cases j <;> simp [relOfTriple] at hij hji ⊢ <;> omega,
          fun i j k hij hjk => by
            have ht := of_decide_eq_true t.property
            exact ht i j k hij hjk⟩
      left_inv := fun M => by
        apply Subtype.ext
        funext i j
        have h01 : ¬ (M.val 0 1 = true ∧ M.val 1 0 = true) := fun h =>
          absurd (M.property.2.1 0 1 h.1 h.2) (by decide)
        have h02 : ¬ (M.val 0 2 = true ∧ M.val 2 0 = true) := fun h =>
          absurd (M.property.2.1 0 2 h.1 h.2) (by decide)
        have h12 : ¬ (M.val 1 2 = true ∧ M.val 2 1 = true) := fun h =>
          absurd (M.property.2.1 1 2 h.1 h.2) (by decide)
        have c01 := hcode _ _ h01
        have c02 := hcode _ _ h02
        have c12 := hcode _ _ h12
        fin_cases i <;> fin_cases j <;>
          simp [relOfTriple, c01.1, c01.2, c02.1, c02.2, c12.1, c12.2,
            M.property.1 0, M.property.1 1, M.property.1 2]
      right_inv := fun t => by
        apply Subtype.ext
        rcases t with ⟨⟨a, b, c⟩, _⟩
        dsimp
        ext <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private theorem half_mul_ceil_half_eq_sq_div_four (n : ℕ) :
    (n / 2) * ((n + 1) / 2) = n ^ 2 / 4 := by
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Nat.even_or_odd n
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    have hsq : (k + k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2, hsq, Nat.mul_div_cancel_left (k * k) (by omega)]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hsq : (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) := by ring
    rw [h1, h2, hsq, Nat.add_mul_div_left 1 (k * (k + 1)) (by omega)]
    simp

theorem partialOrderCount_ge_bipartite (n : ℕ) :
    2 ^ ((n / 2) * ((n + 1) / 2)) ≤ partialOrderCount n := by
  let a := n / 2
  let b := (n + 1) / 2
  have hab : a + b = n := by omega
  let eFin : Fin n ≃ Fin (a + b) := finCongr hab.symm
  let f : Fin (2 ^ (a * b)) → FinPoset n := fun idx =>
    ⟨fun i j => bipartiteRel a b (finToBipartiteMatrix a b idx) (eFin i) (eFin j),
      fun i => bipartiteRel_refl a b _ (eFin i),
      fun i j hij hji => eFin.injective (bipartiteRel_antisymm a b _ hij hji),
      fun i j k hij hjk => bipartiteRel_trans a b _ hij hjk⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply bipartite_causet_family_injective a b
    intro p q
    have hrel :
        (f x).val (eFin.symm p) (eFin.symm q) ↔ (f y).val (eFin.symm p) (eFin.symm q) := by
      rw [hxy]
    simpa [f] using hrel
  rw [partialOrderCount_eq_finPoset_card]
  have : Finite (FinPoset n) :=
    Finite.of_equiv (PartialOrder (Fin n)) (partialOrderEquivFinPoset n)
  calc
    2 ^ (a * b) = Nat.card (Fin (2 ^ (a * b))) := (Nat.card_fin _).symm
    _ ≤ Nat.card (FinPoset n) := Nat.card_le_card_of_injective f hf

theorem partialOrderCount_ge_pow_quarter (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ partialOrderCount n := by
  rw [← half_mul_ceil_half_eq_sq_div_four n]
  exact partialOrderCount_ge_bipartite n

theorem partialOrderCount_pos (n : ℕ) : 0 < partialOrderCount n :=
  lt_of_lt_of_le (Nat.two_pow_pos _) (partialOrderCount_ge_pow_quarter n)

theorem logb_partialOrderCount_ge (n : ℕ) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤ Real.logb 2 (partialOrderCount n : ℝ) := by
  have hpow : ((2 ^ (n ^ 2 / 4) : ℕ) : ℝ) ≤ (partialOrderCount n : ℝ) :=
    Nat.cast_le.mpr (partialOrderCount_ge_pow_quarter n)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n ^ 2 / 4) := by positivity
  calc
    ((n ^ 2 / 4 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (n ^ 2 / 4)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one h2, mul_one]
    _ ≤ Real.logb 2 (partialOrderCount n : ℝ) := by
      apply Real.logb_le_logb_of_le h2 hpos
      simpa [Nat.cast_pow] using hpow

theorem exists_linear_extension :
    ∀ (k : ℕ) {α : Type*} [Fintype α], Fintype.card α = k →
      ∀ (P : PartialOrder α), ∃ e : α ≃ Fin k, ∀ x y : α, P.lt x y → e x < e y := by
  intro k
  induction k with
  | zero =>
    intro α _ hcard _
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty α (Fin 0), fun x => IsEmpty.elim' inferInstance x⟩
  | succ k ih =>
    intro α _ hcard P
    classical
    let _ : PartialOrder α := P
    have hne : (Finset.univ : Finset α).Nonempty := by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
      omega
    obtain ⟨m, -, hm_min⟩ := Finset.exists_minimal hne
    let β := { x : α // x ≠ m }
    have hcardβ : Fintype.card β = k := by
      have hsub := Fintype.card_subtype_compl (fun x : α => x = m)
      simp only [Fintype.card_unique, hcard] at hsub
      exact hsub
    let Pβ : PartialOrder β := Subtype.partialOrder (fun x : α => x ≠ m)
    obtain ⟨eβ, heβ⟩ := ih hcardβ Pβ
    let toFun : α → Fin (k + 1) := fun x =>
      if hx : x = m then 0 else (eβ ⟨x, hx⟩).succ
    let invFun : Fin (k + 1) → α :=
      Fin.cases m (fun j => (eβ.symm j).val)
    have hleft : Function.LeftInverse invFun toFun := by
      intro x
      by_cases hx : x = m
      · simp [toFun, invFun, hx]
      · simp [toFun, invFun, hx]
    have hright : Function.RightInverse invFun toFun := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [toFun, invFun]
      · intro j
        have hne_m : (eβ.symm j).val ≠ m := (eβ.symm j).property
        simp [toFun, invFun, hne_m]
    refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
    intro x y hxy
    by_cases hx : x = m
    · have hy : y ≠ m := by
        intro h
        subst hx; subst h
        exact lt_irrefl _ hxy
      simp [toFun, hx, hy]
    · by_cases hy : y = m
      · subst hy
        exfalso
        have hle : x ≤ y := le_of_lt hxy
        have hge : y ≤ x := hm_min (Finset.mem_univ x) hle
        exact hx (le_antisymm hle hge)
      · change toFun x < toFun y
        simp only [toFun, hx, hy, ↓reduceDIte, Fin.succ_lt_succ_iff]
        exact heβ ⟨x, hx⟩ ⟨y, hy⟩ hxy

def isCover {n : ℕ} (P : PartialOrder (Fin n)) (x y : Fin n) : Prop :=
  P.lt x y ∧ ¬ ∃ z : Fin n, P.lt x z ∧ P.lt z y

def hasseGraph {n : ℕ} (P : PartialOrder (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := isCover P x y ∨ isCover P y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact ((P.lt_iff_le_not_ge x x).mp h.1).2 (P.le_refl x)
    · exact ((P.lt_iff_le_not_ge x x).mp h.1).2 (P.le_refl x)⟩

theorem hasseGraph_cliqueFree_three {n : ℕ} (P : PartialOrder (Fin n)) :
    (hasseGraph P).CliqueFree 3 := by
  obtain ⟨e, he⟩ := exists_linear_extension n (Fintype.card_fin n) P
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  have hcover : ∀ u v : Fin n, (hasseGraph P).Adj u v → e u < e v → isCover P u v := by
    intro u v huv heuv
    rcases huv with h | h
    · exact h
    · have hvu := he v u h.1
      omega
  have hcontra : ∀ u v w : Fin n,
      (hasseGraph P).Adj u v → (hasseGraph P).Adj v w → (hasseGraph P).Adj u w →
      e u < e v → e v < e w → False := by
    intro u v w huv hvw huw heuv hevw
    have c1 := hcover u v huv heuv
    have c2 := hcover v w hvw hevw
    have heuw : e u < e w := by omega
    have c3 := hcover u w huw heuw
    exact c3.2 ⟨v, c1.1, c2.1⟩
  have hne_ab : e a ≠ e b := fun h => (hasseGraph P).ne_of_adj hab (e.injective h)
  have hne_ac : e a ≠ e c := fun h => (hasseGraph P).ne_of_adj hac (e.injective h)
  have hne_bc : e b ≠ e c := fun h => (hasseGraph P).ne_of_adj hbc (e.injective h)
  rcases lt_or_gt_of_ne hne_ab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne_ac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne_bc with h3 | h3
  · exact hcontra a b c hab hbc hac h1 h3
  · exact hcontra a c b hac hbc.symm hab h2 h3
  · omega
  · exact hcontra c a b hac.symm hab hbc.symm h2 h1
  · exact hcontra b a c hab.symm hac hbc h1 h2
  · omega
  · exact hcontra b c a hbc hac.symm hab.symm h3 h2
  · exact hcontra c b a hbc.symm hab.symm hac.symm h3 h1

theorem le_iff_reflTransGen_isCover {n : ℕ} (P : PartialOrder (Fin n)) (x y : Fin n) :
    P.le x y ↔ Relation.ReflTransGen (isCover P) x y := by
  classical
  have hlt_of_le_ne : ∀ u v : Fin n, P.le u v → u ≠ v → P.lt u v := by
    intro u v huv hne
    rw [P.lt_iff_le_not_ge]
    exact ⟨huv, fun hvu => hne (P.le_antisymm u v huv hvu)⟩
  have hle_of_lt : ∀ u v : Fin n, P.lt u v → P.le u v := fun u v h =>
    ((P.lt_iff_le_not_ge u v).mp h).1
  constructor
  · intro hxy
    have haux : ∀ m : ℕ, ∀ u v : Fin n, P.le u v →
        (Finset.univ.filter (fun z : Fin n => P.le u z ∧ P.le z v)).card ≤ m →
        Relation.ReflTransGen (isCover P) u v := by
      intro m
      induction m with
      | zero =>
        intro u v huv hcard
        have hu : u ∈ Finset.univ.filter (fun z : Fin n => P.le u z ∧ P.le z v) := by
          simp [huv]
        have hpos : 0 < (Finset.univ.filter (fun z : Fin n => P.le u z ∧ P.le z v)).card :=
          Finset.card_pos.mpr ⟨u, hu⟩
        omega
      | succ m ih =>
        intro u v huv hcard
        by_cases heq : u = v
        · subst heq
          exact Relation.ReflTransGen.refl
        · have hlt : P.lt u v := hlt_of_le_ne u v huv heq
          by_cases hmid : ∃ z : Fin n, P.lt u z ∧ P.lt z v
          · obtain ⟨z, huz, hzv⟩ := hmid
            have hsub1 : Finset.univ.filter (fun w : Fin n => P.le u w ∧ P.le w z) ⊂
                Finset.univ.filter (fun w : Fin n => P.le u w ∧ P.le w v) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨v, by simp [huv], ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                intro _ hvz
                exact ((P.lt_iff_le_not_ge z v).mp hzv).2 hvz
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                exact ⟨hw.1, P.le_trans w z v hw.2 (hle_of_lt z v hzv)⟩
            have hsub2 : Finset.univ.filter (fun w : Fin n => P.le z w ∧ P.le w v) ⊂
                Finset.univ.filter (fun w : Fin n => P.le u w ∧ P.le w v) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨u, by simp [huv], ?_⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
                intro hzu _
                exact ((P.lt_iff_le_not_ge u z).mp huz).2 hzu
              · intro w hw
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
                exact ⟨P.le_trans u z w (hle_of_lt u z huz) hw.1, hw.2⟩
            have h1 : Relation.ReflTransGen (isCover P) u z :=
              ih u z (hle_of_lt u z huz)
                (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub1) hcard))
            have h2 : Relation.ReflTransGen (isCover P) z v :=
              ih z v (hle_of_lt z v hzv)
                (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub2) hcard))
            exact h1.trans h2
          · exact Relation.ReflTransGen.single ⟨hlt, hmid⟩
    exact haux _ x y hxy le_rfl
  · intro hrt
    induction hrt with
    | refl => exact P.le_refl x
    | tail _ hbc ih => exact P.le_trans _ _ _ ih (hle_of_lt _ _ hbc.1)

theorem partialOrderCount_le_factorial_mul_triangleFreeCount (n : ℕ) :
    partialOrderCount n ≤ n.factorial * triangleFreeCount n := by
  classical
  let Target := Equiv.Perm (Fin n) × { G : SimpleGraph (Fin n) // G.CliqueFree 3 }
  let linExt : PartialOrder (Fin n) → Equiv.Perm (Fin n) := fun P =>
    Classical.choose (exists_linear_extension n (Fintype.card_fin n) P)
  have hlinExt : ∀ (P : PartialOrder (Fin n)) (x y : Fin n),
      P.lt x y → linExt P x < linExt P y := fun P =>
    Classical.choose_spec (exists_linear_extension n (Fintype.card_fin n) P)
  let enc : PartialOrder (Fin n) → Target := fun P =>
    (linExt P, ⟨hasseGraph P, hasseGraph_cliqueFree_three P⟩)
  have henc : Function.Injective enc := by
    intro P₁ P₂ h
    have he : linExt P₁ = linExt P₂ := congrArg Prod.fst h
    have hg : hasseGraph P₁ = hasseGraph P₂ := congrArg (fun t => t.2.val) h
    have hcov : ∀ x y : Fin n, isCover P₁ x y ↔ isCover P₂ x y := by
      intro x y
      have h1 : isCover P₁ x y ↔ (hasseGraph P₁).Adj x y ∧ linExt P₁ x < linExt P₁ y := by
        constructor
        · intro hc
          exact ⟨Or.inl hc, hlinExt P₁ x y hc.1⟩
        · rintro ⟨hadj, hlt⟩
          rcases hadj with hc | hc
          · exact hc
          · have hgt := hlinExt P₁ y x hc.1
            omega
      have h2 : isCover P₂ x y ↔ (hasseGraph P₂).Adj x y ∧ linExt P₂ x < linExt P₂ y := by
        constructor
        · intro hc
          exact ⟨Or.inl hc, hlinExt P₂ x y hc.1⟩
        · rintro ⟨hadj, hlt⟩
          rcases hadj with hc | hc
          · exact hc
          · have hgt := hlinExt P₂ y x hc.1
            omega
      rw [h1, h2, he, hg]
    apply PartialOrder.ext
    intro x y
    rw [le_iff_reflTransGen_isCover P₁, le_iff_reflTransGen_isCover P₂]
    have hcov_eq : isCover P₁ = isCover P₂ :=
      funext fun a => funext fun b => propext (hcov a b)
    rw [hcov_eq]
  have : Finite Target := inferInstance
  unfold partialOrderCount triangleFreeCount
  calc
    Nat.card (PartialOrder (Fin n)) ≤ Nat.card Target :=
      Nat.card_le_card_of_injective enc henc
    _ = Nat.card (Equiv.Perm (Fin n)) *
        Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 } :=
      Nat.card_prod _ _
    _ = n.factorial * Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 } := by
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]

assert_pure_kernel partialOrderCount_eq_fintype_card
assert_pure_kernel partialOrderCount_eq_finPoset_card
assert_pure_kernel partialOrderCount_zero
assert_pure_kernel partialOrderCount_one
assert_pure_kernel partialOrderCount_two
assert_pure_kernel partialOrderCount_three
assert_pure_kernel partialOrderCount_ge_bipartite
assert_pure_kernel partialOrderCount_ge_pow_quarter
assert_pure_kernel partialOrderCount_pos
assert_pure_kernel logb_partialOrderCount_ge
assert_pure_kernel exists_linear_extension
assert_pure_kernel hasseGraph_cliqueFree_three
assert_pure_kernel le_iff_reflTransGen_isCover
assert_pure_kernel partialOrderCount_le_factorial_mul_triangleFreeCount

assert_no_sorry partialOrderCount_eq_fintype_card
assert_no_sorry partialOrderCount_eq_finPoset_card
assert_no_sorry partialOrderCount_zero
assert_no_sorry partialOrderCount_one
assert_no_sorry partialOrderCount_two
assert_no_sorry partialOrderCount_three
assert_no_sorry partialOrderCount_ge_bipartite
assert_no_sorry partialOrderCount_ge_pow_quarter
assert_no_sorry partialOrderCount_pos
assert_no_sorry logb_partialOrderCount_ge
assert_no_sorry exists_linear_extension
assert_no_sorry hasseGraph_cliqueFree_three
assert_no_sorry le_iff_reflTransGen_isCover
assert_no_sorry partialOrderCount_le_factorial_mul_triangleFreeCount

end PhysProof.Pregeometry.KleitmanRothschild
