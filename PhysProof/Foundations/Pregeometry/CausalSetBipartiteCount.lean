import PhysProof.Util.AssertPureKernel

/-! Bipartite Causal Set Count — Pure-Init Kleitman-Rothschild height-2 partial-order injection proving at least 2^(a * b) labeled causal sets on a + b elements. -/

namespace PhysProof.Pregeometry.BipartiteCount

def bipartiteRel (a b : Nat) (E : Fin a → Fin b → Bool) (i j : Fin (a + b)) : Prop :=
  i = j ∨ ∃ (hi : i.val < a) (hj : a ≤ j.val),
    E ⟨i.val, hi⟩ ⟨j.val - a, Nat.sub_lt_left_of_lt_add hj j.isLt⟩ = true

theorem bipartiteRel_refl (a b : Nat) (E : Fin a → Fin b → Bool) (i : Fin (a + b)) :
    bipartiteRel a b E i i :=
  Or.inl rfl

theorem bipartiteRel_antisymm (a b : Nat) (E : Fin a → Fin b → Bool)
    {i j : Fin (a + b)} (hij : bipartiteRel a b E i j) (hji : bipartiteRel a b E j i) :
    i = j := by
  cases hij with
  | inl h => exact h
  | inr h1 =>
    cases hji with
    | inl h => exact h.symm
    | inr h2 =>
      cases h1 with
      | intro hi1 h1' =>
        cases h2 with
        | intro hj1 h2' =>
          cases h2' with
          | intro hi2 _ => omega

theorem bipartiteRel_trans (a b : Nat) (E : Fin a → Fin b → Bool)
    {i j k : Fin (a + b)} (hij : bipartiteRel a b E i j) (hjk : bipartiteRel a b E j k) :
    bipartiteRel a b E i k := by
  cases hij with
  | inl h => subst h; exact hjk
  | inr h1 =>
    cases hjk with
    | inl h => subst h; exact Or.inr h1
    | inr h2 =>
      cases h1 with
      | intro _ h1' =>
        cases h1' with
        | intro hj1 _ =>
          cases h2 with
          | intro hj2 _ => omega

theorem bipartiteRel_ext (a b : Nat) {E₁ E₂ : Fin a → Fin b → Bool}
    (h : ∀ i j : Fin (a + b), bipartiteRel a b E₁ i j ↔ bipartiteRel a b E₂ i j) :
    E₁ = E₂ := by
  funext u v
  let i : Fin (a + b) := ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right a b)⟩
  let j : Fin (a + b) := ⟨a + v.val, Nat.add_lt_add_left v.isLt a⟩
  have hne : i ≠ j := by
    intro heq
    have hv : u.val = a + v.val := congrArg Fin.val heq
    omega
  have hij := h i j
  have hL : bipartiteRel a b E₁ i j ↔ E₁ u v = true := by
    constructor
    · intro hrel
      cases hrel with
      | inl heq => exact False.elim (hne heq)
      | inr hex =>
        cases hex with
        | intro hi hex' =>
          cases hex' with
          | intro hj hE =>
            have hu : (⟨i.val, hi⟩ : Fin a) = u := Fin.ext rfl
            have hv : (⟨j.val - a, Nat.sub_lt_left_of_lt_add hj j.isLt⟩ : Fin b) = v :=
              Fin.ext (Nat.add_sub_cancel_left a v.val)
            rw [hu, hv] at hE
            exact hE
    · intro hE
      refine Or.inr ⟨u.isLt, Nat.le_add_right a v.val, ?_⟩
      have hv : (⟨(a + v.val) - a, Nat.sub_lt_left_of_lt_add (Nat.le_add_right a v.val) j.isLt⟩ : Fin b) = v :=
        Fin.ext (Nat.add_sub_cancel_left a v.val)
      rw [hv]
      exact hE
  have hR : bipartiteRel a b E₂ i j ↔ E₂ u v = true := by
    constructor
    · intro hrel
      cases hrel with
      | inl heq => exact False.elim (hne heq)
      | inr hex =>
        cases hex with
        | intro hi hex' =>
          cases hex' with
          | intro hj hE =>
            have hu : (⟨i.val, hi⟩ : Fin a) = u := Fin.ext rfl
            have hv : (⟨j.val - a, Nat.sub_lt_left_of_lt_add hj j.isLt⟩ : Fin b) = v :=
              Fin.ext (Nat.add_sub_cancel_left a v.val)
            rw [hu, hv] at hE
            exact hE
    · intro hE
      refine Or.inr ⟨u.isLt, Nat.le_add_right a v.val, ?_⟩
      have hv : (⟨(a + v.val) - a, Nat.sub_lt_left_of_lt_add (Nat.le_add_right a v.val) j.isLt⟩ : Fin b) = v :=
        Fin.ext (Nat.add_sub_cancel_left a v.val)
      rw [hv]
      exact hE
  have hiff : E₁ u v = true ↔ E₂ u v = true := hL.symm.trans (hij.trans hR)
  cases h1 : E₁ u v <;> cases h2 : E₂ u v
  · rfl
  · rw [h1, h2] at hiff
    exact False.elim (Bool.false_ne_true (hiff.mpr rfl))
  · rw [h1, h2] at hiff
    exact False.elim (Bool.false_ne_true (hiff.mp rfl))
  · rfl

private theorem nat_eq_of_bit_eq (k : Nat) :
    ∀ x y : Nat, x < 2 ^ k → y < 2 ^ k →
      (∀ i : Nat, i < k → (x / 2 ^ i) % 2 = (y / 2 ^ i) % 2) → x = y := by
  induction k with
  | zero =>
    intro x y hx hy _
    have hx0 : x < 1 := hx
    have hy0 : y < 1 := hy
    omega
  | succ k ih =>
    intro x y hx hy hbits
    have h0 : x % 2 = y % 2 := by
      have h := hbits 0 (Nat.zero_lt_succ k)
      simpa using h
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hx' : x / 2 < 2 ^ k := by omega
    have hy' : y / 2 < 2 ^ k := by omega
    have hshift : ∀ i : Nat, i < k → ((x / 2) / 2 ^ i) % 2 = ((y / 2) / 2 ^ i) % 2 := by
      intro i hi
      have h := hbits (i + 1) (Nat.succ_lt_succ hi)
      rw [Nat.pow_succ'] at h
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      exact h
    have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2) hx' hy' hshift
    omega

def finToBipartiteMatrix (a b : Nat) (idx : Fin (2 ^ (a * b))) (u : Fin a) (v : Fin b) : Bool :=
  decide ((idx.val / 2 ^ (u.val * b + v.val)) % 2 = 1)

theorem finToBipartiteMatrix_injective (a b : Nat) {x y : Fin (2 ^ (a * b))}
    (h : finToBipartiteMatrix a b x = finToBipartiteMatrix a b y) : x = y := by
  apply Fin.ext
  apply nat_eq_of_bit_eq (a * b) x.val y.val x.isLt y.isLt
  intro i hi
  have hbpos : 0 < b := by
    cases b with
    | zero => rw [Nat.mul_zero] at hi; exact False.elim (Nat.not_lt_zero i hi)
    | succ b' => exact Nat.zero_lt_succ b'
  have hdiv_lt : i / b < a := by
    exact (Nat.div_lt_iff_lt_mul hbpos).mpr hi
  have hmod_lt : i % b < b := Nat.mod_lt i hbpos
  let u : Fin a := ⟨i / b, hdiv_lt⟩
  let v : Fin b := ⟨i % b, hmod_lt⟩
  have huv : u.val * b + v.val = i := by
    show (i / b) * b + i % b = i
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i b
  have hcell : finToBipartiteMatrix a b x u v = finToBipartiteMatrix a b y u v :=
    congrFun (congrFun h u) v
  unfold finToBipartiteMatrix at hcell
  rw [huv] at hcell
  have hx2 : (x.val / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (Nat.zero_lt_succ 1)
  have hy2 : (y.val / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (Nat.zero_lt_succ 1)
  by_cases h1 : (x.val / 2 ^ i) % 2 = 1
  · rw [decide_eq_true h1] at hcell
    have h2 : (y.val / 2 ^ i) % 2 = 1 := of_decide_eq_true hcell.symm
    rw [h1, h2]
  · rw [decide_eq_false h1] at hcell
    have h2 : ¬ ((y.val / 2 ^ i) % 2 = 1) := of_decide_eq_false hcell.symm
    omega

theorem bipartite_causet_family_injective (a b : Nat) {x y : Fin (2 ^ (a * b))}
    (h : ∀ p q : Fin (a + b),
      bipartiteRel a b (finToBipartiteMatrix a b x) p q ↔
        bipartiteRel a b (finToBipartiteMatrix a b y) p q) :
    x = y :=
  finToBipartiteMatrix_injective a b (bipartiteRel_ext a b h)

theorem bipartite_causet_two_by_two_distinct :
    ¬ (∀ p q : Fin (2 + 2),
      bipartiteRel 2 2 (finToBipartiteMatrix 2 2 ⟨0, by decide⟩) p q ↔
        bipartiteRel 2 2 (finToBipartiteMatrix 2 2 ⟨1, by decide⟩) p q) := by
  intro h
  have heq := bipartite_causet_family_injective 2 2 h
  have hv : (0 : Nat) = 1 := congrArg Fin.val heq
  omega

assert_pure_kernel bipartiteRel_refl
assert_pure_kernel bipartiteRel_antisymm
assert_pure_kernel bipartiteRel_trans
assert_pure_kernel bipartiteRel_ext
assert_pure_kernel finToBipartiteMatrix_injective
assert_pure_kernel bipartite_causet_family_injective
assert_pure_kernel bipartite_causet_two_by_two_distinct

end PhysProof.Pregeometry.BipartiteCount
