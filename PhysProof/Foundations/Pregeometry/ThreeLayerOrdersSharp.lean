import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersRatio

/-! Sharp count of full three-layer orders — with `E = n + ⌊(n+1)/2⌋ ⌈(n+1)/2⌉` there are at most `2 ^ E` of them on `n` labelled points and, for `n ≥ 23` and up to a quadratic polynomial factor in `n`, at least `2 ^ E`. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset

abbrev SharpCode (n : ℕ) : Type :=
  Σ _ : Finset (Fin n), Finset (Fin n) × (Fin n → Finset (Fin n))

open Classical in
noncomputable def sharpCode {n : ℕ} (P : PartialOrder (Fin n)) : SharpCode n :=
  ⟨Finset.univ.filter fun x => (∃ y, P.lt y x) ∧ ∃ y, P.lt x y,
    Finset.univ.filter fun x => ¬ ∃ y, P.lt y x,
    fun x => Finset.univ.filter fun y =>
      ((∃ y, P.lt y x) ∧ ∃ y, P.lt x y) ∧ (P.lt y x ∨ P.lt x y)⟩

def SharpCode.rel {n : ℕ} (c : SharpCode n) (x y : Fin n) : Prop :=
  (x ∈ c.2.1 ∧ y ∈ c.1 ∧ x ∈ c.2.2 y) ∨ (x ∈ c.1 ∧ (y ∉ c.2.1 ∧ y ∉ c.1) ∧ y ∈ c.2.2 x) ∨
    (x ∈ c.2.1 ∧ y ∉ c.2.1 ∧ y ∉ c.1)

noncomputable def sharpCodes (n : ℕ) : Finset (SharpCode n) :=
  Finset.univ.sigma fun B =>
    Bᶜ.powerset ×ˢ Fintype.piFinset fun x => if x ∈ B then Bᶜ.powerset else {∅}

theorem card_sharpCodes_le (n : ℕ) :
    (sharpCodes n).card ≤ 2 ^ n * 2 ^ (((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
  rw [sharpCodes, Finset.card_sigma]
  have h : ∀ B ∈ (Finset.univ : Finset (Finset (Fin n))),
      (Bᶜ.powerset ×ˢ Fintype.piFinset fun x => if x ∈ B then Bᶜ.powerset else {∅}).card ≤
        2 ^ (((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
    intro B _
    have hc : ∀ x : Fin n, (if x ∈ B then Bᶜ.powerset else {∅} : Finset (Finset (Fin n))).card =
        if x ∈ B then 2 ^ Bᶜ.card else 1 := by
      intro x
      split_ifs
      · rw [Finset.card_powerset]
      · rfl
    rw [Finset.card_product, Finset.card_powerset, Fintype.card_piFinset,
      Finset.prod_congr rfl fun x _ => hc x, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hs : B.card + 1 + Bᶜ.card = n + 1 := by
      have := Finset.card_add_card_compl B
      rw [Fintype.card_fin] at this
      omega
    have := mul_le_half_mul_half (B.card + 1) Bᶜ.card
    rw [hs] at this
    refine le_trans (le_of_eq ?_) this
    ring
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul]

theorem sharpCode_spec {n : ℕ} {P : PartialOrder (Fin n)} (hP : FullThreeLayer P) :
    sharpCode P ∈ sharpCodes n ∧ ∀ x y, P.lt x y ↔ (sharpCode P).rel x y := by
  classical
  obtain ⟨A, B, C, hAB, hAC, hBC, R, S, hf, rfl⟩ := hP
  have ab := @(Finset.disjoint_left.mp hAB)
  have ac := @(Finset.disjoint_left.mp hAC)
  have bc := @(Finset.disjoint_left.mp hBC)
  have hcov := hf.1
  have hbot := mem_bottom_iff hAB hAC hBC hf
  have htop := mem_top_iff hAB hAC hBC hf
  have hmid := mem_middle_iff hAB hBC hf
  have hmid' : ∀ x, x ∈ B ↔ (∃ y, (layeredOrder A B C hAB hAC hBC R S).lt y x) ∧
      ∃ y, (layeredOrder A B C hAB hAC hBC R S).lt x y := by
    intro x
    rw [hmid x, hbot x, htop x, not_not, not_not]
  have hlt := layeredOrder_lt hAB hAC hBC R S
  generalize layeredOrder A B C hAB hAC hBC R S = P at *
  have cB : ∀ x, x ∈ (sharpCode P).1 ↔ x ∈ B := by
    intro x
    rw [hmid' x, sharpCode, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have cA : ∀ x, x ∈ (sharpCode P).2.1 ↔ x ∈ A := by
    intro x
    rw [hbot x, sharpCode, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have cG : ∀ x y, y ∈ (sharpCode P).2.2 x ↔ x ∈ B ∧ (P.lt y x ∨ P.lt x y) := by
    intro x y
    rw [hmid' x, sharpCode, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have down : ∀ x y, x ∈ B → P.lt y x → y ∈ A := by
    intro x y hx h
    rcases (hlt y x).mp h with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h2 (bc hx)
    · exact h1
  have up : ∀ x y, x ∈ B → P.lt x y → y ∈ C := by
    intro x y hx h
    rcases (hlt x y).mp h with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩
    · exact absurd hx (ab h1)
    · exact h2
    · exact h2
  constructor
  · rw [sharpCodes, Finset.mem_sigma, Finset.mem_product, Finset.mem_powerset,
      Fintype.mem_piFinset]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_compl, cB]
      exact ab ((cA x).mp hx)
    · intro x
      by_cases hx : x ∈ B
      · rw [if_pos ((cB x).mpr hx), Finset.mem_powerset]
        intro y hy
        rw [Finset.mem_compl, cB]
        rcases ((cG x y).mp hy).2 with h | h
        · exact ab (down x y hx h)
        · exact fun hyB => bc hyB (up x y hx h)
      · rw [if_neg (fun h => hx ((cB x).mp h)), Finset.mem_singleton]
        exact Finset.eq_empty_of_forall_notMem fun y hy => hx ((cG x y).mp hy).1
  · intro x y
    have cC : y ∉ (sharpCode P).2.1 ∧ y ∉ (sharpCode P).1 ↔ y ∈ C := by
      rw [cA, cB]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hcov y with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      · exact fun h => ⟨fun h' => ac h' h, fun h' => bc h' h⟩
    unfold SharpCode.rel
    rw [cC, cA, cB, cB, cG, cG]
    constructor
    · intro h
      rcases (hlt x y).mp h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, h2, Or.inl h⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h1, Or.inr h⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (⟨h1, h2, -, h | h⟩ | ⟨h1, h2, -, h | h⟩ | ⟨h1, h2⟩)
      · exact h
      · exact absurd (up y x h2 h) (ac h1)
      · exact absurd h2 (ac (down x y h1 h))
      · exact h
      · exact (hlt x y).mpr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem threeLayerCount_upper (n : ℕ) :
    threeLayerCount n ≤ 2 ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) := by
  rw [pow_add]
  refine le_trans ?_ (card_sharpCodes_le n)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn sharpCode ?_ ?_ (Finset.finite_toSet _)
  · exact fun P hP => Finset.mem_coe.mpr (sharpCode_spec hP).1
  · intro P hP Q hQ h
    refine PartialOrder.ext_lt fun x y => ?_
    exact ((sharpCode_spec hP).2 x y).trans (by rw [h]; exact ((sharpCode_spec hQ).2 x y).symm)

theorem threeLayerCount_two_sided {n : ℕ} (hn : 23 ≤ n) :
    threeLayerCount n ≤ 2 ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) ∧
      2 ^ (n + ((n + 1) / 2) * ((n + 1 + 1) / 2)) ≤
        2 * (n + 1) * ((n + 1) / 2 + 1) * threeLayerCount n := by
  refine ⟨threeLayerCount_upper n, le_trans (le_of_eq ?_) (threeLayerCount_lower hn)⟩
  rw [← pow_add, ← pow_add, show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
  congr 1
  ring

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.threeLayerCount_two_sided
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.threeLayerCount_two_sided
