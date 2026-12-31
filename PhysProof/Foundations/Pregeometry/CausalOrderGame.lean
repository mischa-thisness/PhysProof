import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Foundations.Pregeometry.CausalOrderFromBitsLimits
import PhysProof.Foundations.InformationTheory.ShannonEntropy

/-! Causal Order Game — Deterministic classical 3-player binary game on uniform inputs separating fixed order (5/8), adaptive order (3/4), and consistent circleRule (1), with 2-player collapse; no physical loops claimed. -/

namespace PhysProof.Pregeometry.CausalOrderGame

open PhysProof.Pregeometry.CausalOrderFromBits PhysProof.InformationTheory
open scoped BigOperators

universe u

def targetBit (j : Fin 3) (x : Fin 3 → Bool) : Bool :=
  !x (j + 1) && x (j + 2)

abbrev winsOn (x : Fin 3 → Bool) (guess : Fin 3 → Bool) : Prop :=
  ∀ j : Fin 3, guess j = targetBit j x

def winCount (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : ℕ :=
  (Finset.univ.filter fun x : Fin 3 → Bool => winsOn x (play x)).card

noncomputable def winProb (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : ℝ :=
  (winCount play : ℝ) / 8

noncomputable def expectedWinProb {ι : Type u} [Fintype ι]
    (d : FinDist ι) (strat : ι → (Fin 3 → Bool) → (Fin 3 → Bool)) : ℝ :=
  ∑ k : ι, d.prob k * winProb (strat k)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FixedOrderStrategy where
  order : Equiv.Perm (Fin 3)
  firstGuess : Bool → Bool
  secondGuess : Bool → Bool → Bool
  thirdGuess : Bool → Bool → Bool → Bool

def FixedOrderStrategy.play (s : FixedOrderStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j =>
    if j = s.order 0 then s.firstGuess (x (s.order 0))
    else if j = s.order 1 then s.secondGuess (x (s.order 0)) (x (s.order 1))
    else s.thirdGuess (x (s.order 0)) (x (s.order 1)) (x (s.order 2))

def RespectsFixedOrder (π : Equiv.Perm (Fin 3))
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : Prop :=
  (∀ x y : Fin 3 → Bool, x (π 0) = y (π 0) → play x (π 0) = play y (π 0)) ∧
  (∀ x y : Fin 3 → Bool, x (π 0) = y (π 0) → x (π 1) = y (π 1) →
    play x (π 1) = play y (π 1))

def cyclePerm : Equiv.Perm (Fin 3) where
  toFun j := j + 1
  invFun j := j + 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

def fixedOrderWitness : FixedOrderStrategy where
  order := Equiv.refl (Fin 3)
  firstGuess := fun _ => false
  secondGuess := fun x0 _ => x0
  thirdGuess := fun x0 x1 _ => !x0 && x1

def fixedOrderWitnessRot : FixedOrderStrategy where
  order := cyclePerm
  firstGuess := fun _ => false
  secondGuess := fun x0 _ => x0
  thirdGuess := fun x0 x1 _ => !x0 && x1

private lemma winCount_le_sub (play : (Fin 3 → Bool) → (Fin 3 → Bool))
    (S : Finset (Fin 3 → Bool)) (hS : ∀ x ∈ S, ¬ winsOn x (play x)) :
    winCount play + S.card ≤ 8 := by
  unfold winCount
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin 3 → Bool => winsOn x (play x)) S :=
    Finset.disjoint_left.mpr fun x hx hxS => hS x hxS (Finset.mem_filter.mp hx).2
  have hle := Finset.card_le_univ
    ((Finset.univ.filter fun x : Fin 3 → Bool => winsOn x (play x)) ∪ S)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have huniv : Fintype.card (Fin 3 → Bool) = 8 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  omega

private lemma losing_of_same_guess_diff_target
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) (j : Fin 3) (x y : Fin 3 → Bool)
    (hplay : play x j = play y j) (htarget : targetBit j x ≠ targetBit j y) :
    ∃ u, (u = x ∨ u = y) ∧ ¬ winsOn u (play u) := by
  by_cases hx : winsOn x (play x)
  · refine ⟨y, Or.inr rfl, fun hy => htarget ?_⟩
    rw [← hx j, hplay, hy j]
  · exact ⟨x, Or.inl rfl, hx⟩

private lemma winProb_le_of_winCount_le {play : (Fin 3 → Bool) → (Fin 3 → Bool)} {n : ℕ}
    (h : winCount play ≤ n) : winProb play ≤ (n : ℝ) / 8 := by
  unfold winProb
  have hR : (winCount play : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  linarith

private lemma expectedWinProb_le {ι : Type u} [Fintype ι] (d : FinDist ι)
    (strat : ι → (Fin 3 → Bool) → (Fin 3 → Bool)) (c : ℝ)
    (h : ∀ k, winProb (strat k) ≤ c) :
    expectedWinProb d strat ≤ c := by
  calc expectedWinProb d strat
      = ∑ k, d.prob k * winProb (strat k) := rfl
    _ ≤ ∑ k, d.prob k * c :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (d.nonneg k)
    _ = (∑ k, d.prob k) * c := (Finset.sum_mul ..).symm
    _ = c := by rw [d.sum_one, one_mul]

private lemma expectedWinProb_uniform_bool
    (p₁ p₂ : (Fin 3 → Bool) → (Fin 3 → Bool)) (c : ℝ)
    (h₁ : winProb p₁ = c) (h₂ : winProb p₂ = c) :
    expectedWinProb (uniformDist Bool) (fun b => if b then p₁ else p₂) = c := by
  unfold expectedWinProb uniformDist
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Fintype.card_bool, Nat.cast_ofNat, h₁, h₂]
  ring

private lemma winCount_eq_bool_card (play : (Fin 3 → Bool) → (Fin 3 → Bool)) :
    winCount play =
      (Finset.univ.filter fun t : Bool × Bool × Bool =>
        winsOn ![t.1, t.2.1, t.2.2] (play ![t.1, t.2.1, t.2.2])).card := by
  unfold winCount
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun x => by
        funext j
        fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x _ y _ h => e.injective h) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hinv : ![x 0, x 1, x 2] = x := e.left_inv x
    simpa only [e, Equiv.coe_fn_mk, hinv] using hx
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨e.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, e.apply_symm_apply t⟩

private lemma perm_fin3_cases (π : Equiv.Perm (Fin 3)) :
    (π 1 = π 0 + 1 ∧ π 2 = π 0 + 2) ∨ (π 1 = π 0 + 2 ∧ π 2 = π 0 + 1) := by
  have h01 : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
  have h02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have h12 : π 1 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have haux : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide
  exact haux (π 0) (π 1) (π 2) h01 h02 h12

private lemma fixedOrder_respects (s : FixedOrderStrategy) :
    RespectsFixedOrder s.order s.play := by
  have h10 : s.order 1 ≠ s.order 0 := fun h => absurd (s.order.injective h) (by decide)
  refine ⟨fun x y h0 => ?_, fun x y h0 h1 => ?_⟩
  · simp only [FixedOrderStrategy.play, ↓reduceIte, h0]
  · simp only [FixedOrderStrategy.play, h10, ↓reduceIte, h0, h1]

private lemma respectsFixedOrder_winCount_le (π : Equiv.Perm (Fin 3))
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) (h : RespectsFixedOrder π play) :
    winCount play ≤ 5 := by
  set i₀ : Fin 3 := π 0
  set i₁ : Fin 3 := π 1
  have h10 : i₁ ≠ i₀ := fun heq => absurd (π.injective heq) (by decide)
  let mk : Bool → Bool → Bool → (Fin 3 → Bool) := fun b0 b1 b2 j =>
    if j = i₀ then b0 else if j = i₁ then b1 else b2
  have hmk0 : ∀ b0 b1 b2, mk b0 b1 b2 i₀ = b0 := fun _ _ _ => by simp [mk]
  have hmk1 : ∀ b0 b1 b2, mk b0 b1 b2 i₁ = b1 := fun _ _ _ => by simp [mk, h10]
  rcases perm_fin3_cases π with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h20 : i₀ + 2 ≠ i₀ := (by decide : ∀ a : Fin 3, a + 2 ≠ a) i₀
    have h21 : i₀ + 2 ≠ i₁ := by
      rw [show i₁ = i₀ + 1 from h1]
      exact (by decide : ∀ a : Fin 3, a + 2 ≠ a + 1) i₀
    have hmk2 : ∀ b0 b1 b2, mk b0 b1 b2 (i₀ + 2) = b2 := fun _ _ _ => by simp [mk, h20, h21]
    have ht0 : ∀ b0 b1 b2, targetBit i₀ (mk b0 b1 b2) = (!b1 && b2) := by
      intro b0 b1 b2
      unfold targetBit
      rw [show i₀ + 1 = i₁ from h1.symm, hmk1, hmk2]
    have ht1 : ∀ b0 b1 b2, targetBit i₁ (mk b0 b1 b2) = (!b2 && b0) := by
      intro b0 b1 b2
      unfold targetBit
      have hs1 : i₁ + 1 = i₀ + 2 := by
        rw [show i₁ = i₀ + 1 from h1]
        exact (by decide : ∀ a : Fin 3, (a + 1) + 1 = a + 2) i₀
      have hs2 : i₁ + 2 = i₀ := by
        rw [show i₁ = i₀ + 1 from h1]
        exact (by decide : ∀ a : Fin 3, (a + 1) + 2 = a) i₀
      rw [hs1, hs2, hmk2, hmk0]
    obtain ⟨u₁, hu₁, hl₁⟩ := losing_of_same_guess_diff_target play i₀
      (mk false false false) (mk false false true)
      (h.1 _ _ (by change mk false false false i₀ = mk false false true i₀; simp [hmk0]))
      (by simp [ht0])
    obtain ⟨u₂, hu₂, hl₂⟩ := losing_of_same_guess_diff_target play i₁
      (mk true false false) (mk true false true)
      (h.2 _ _ (by change mk true false false i₀ = mk true false true i₀; simp [hmk0])
        (by change mk true false false i₁ = mk true false true i₁; simp [hmk1]))
      (by simp [ht1])
    obtain ⟨u₃, hu₃, hl₃⟩ := losing_of_same_guess_diff_target play i₁
      (mk true true false) (mk true true true)
      (h.2 _ _ (by change mk true true false i₀ = mk true true true i₀; simp [hmk0])
        (by change mk true true false i₁ = mk true true true i₁; simp [hmk1]))
      (by simp [ht1])
    have hu₁0 : u₁ i₀ = false := hu₁.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₂0 : u₂ i₀ = true := hu₂.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₂1 : u₂ i₁ = false := hu₂.elim (fun he => by rw [he, hmk1]) (fun he => by rw [he, hmk1])
    have hu₃0 : u₃ i₀ = true := hu₃.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₃1 : u₃ i₁ = true := hu₃.elim (fun he => by rw [he, hmk1]) (fun he => by rw [he, hmk1])
    have hd12 : u₁ ≠ u₂ := fun he => by
      have := congrFun he i₀
      rw [hu₁0, hu₂0] at this
      contradiction
    have hd13 : u₁ ≠ u₃ := fun he => by
      have := congrFun he i₀
      rw [hu₁0, hu₃0] at this
      contradiction
    have hd23 : u₂ ≠ u₃ := fun he => by
      have := congrFun he i₁
      rw [hu₂1, hu₃1] at this
      contradiction
    have hcard : ({u₁, u₂, u₃} : Finset (Fin 3 → Bool)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hd12, hd13, hd23]
    have hsub := winCount_le_sub play {u₁, u₂, u₃} fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    omega
  · have h20 : i₀ + 1 ≠ i₀ := (by decide : ∀ a : Fin 3, a + 1 ≠ a) i₀
    have h21 : i₀ + 1 ≠ i₁ := by
      rw [show i₁ = i₀ + 2 from h1]
      exact (by decide : ∀ a : Fin 3, a + 1 ≠ a + 2) i₀
    have hmk2 : ∀ b0 b1 b2, mk b0 b1 b2 (i₀ + 1) = b2 := fun _ _ _ => by simp [mk, h20, h21]
    have ht0 : ∀ b0 b1 b2, targetBit i₀ (mk b0 b1 b2) = (!b2 && b1) := by
      intro b0 b1 b2
      unfold targetBit
      rw [show i₀ + 2 = i₁ from h1.symm, hmk2, hmk1]
    have ht1 : ∀ b0 b1 b2, targetBit i₁ (mk b0 b1 b2) = (!b0 && b2) := by
      intro b0 b1 b2
      unfold targetBit
      have hs1 : i₁ + 1 = i₀ := by
        rw [show i₁ = i₀ + 2 from h1]
        exact (by decide : ∀ a : Fin 3, (a + 2) + 1 = a) i₀
      have hs2 : i₁ + 2 = i₀ + 1 := by
        rw [show i₁ = i₀ + 2 from h1]
        exact (by decide : ∀ a : Fin 3, (a + 2) + 2 = a + 1) i₀
      rw [hs1, hs2, hmk0, hmk2]
    obtain ⟨u₁, hu₁, hl₁⟩ := losing_of_same_guess_diff_target play i₀
      (mk true false false) (mk true true false)
      (h.1 _ _ (by change mk true false false i₀ = mk true true false i₀; simp [hmk0]))
      (by simp [ht0])
    obtain ⟨u₂, hu₂, hl₂⟩ := losing_of_same_guess_diff_target play i₁
      (mk false false false) (mk false false true)
      (h.2 _ _ (by change mk false false false i₀ = mk false false true i₀; simp [hmk0])
        (by change mk false false false i₁ = mk false false true i₁; simp [hmk1]))
      (by simp [ht1])
    obtain ⟨u₃, hu₃, hl₃⟩ := losing_of_same_guess_diff_target play i₁
      (mk false true false) (mk false true true)
      (h.2 _ _ (by change mk false true false i₀ = mk false true true i₀; simp [hmk0])
        (by change mk false true false i₁ = mk false true true i₁; simp [hmk1]))
      (by simp [ht1])
    have hu₁0 : u₁ i₀ = true := hu₁.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₂0 : u₂ i₀ = false := hu₂.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₂1 : u₂ i₁ = false := hu₂.elim (fun he => by rw [he, hmk1]) (fun he => by rw [he, hmk1])
    have hu₃0 : u₃ i₀ = false := hu₃.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
    have hu₃1 : u₃ i₁ = true := hu₃.elim (fun he => by rw [he, hmk1]) (fun he => by rw [he, hmk1])
    have hd12 : u₁ ≠ u₂ := fun he => by
      have := congrFun he i₀
      rw [hu₁0, hu₂0] at this
      contradiction
    have hd13 : u₁ ≠ u₃ := fun he => by
      have := congrFun he i₀
      rw [hu₁0, hu₃0] at this
      contradiction
    have hd23 : u₂ ≠ u₃ := fun he => by
      have := congrFun he i₁
      rw [hu₂1, hu₃1] at this
      contradiction
    have hcard : ({u₁, u₂, u₃} : Finset (Fin 3 → Bool)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hd12, hd13, hd23]
    have hsub := winCount_le_sub play {u₁, u₂, u₃} fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    omega

private lemma winCount_fixedOrderWitness : winCount fixedOrderWitness.play = 5 := by
  rw [winCount_eq_bool_card]
  decide

private lemma winCount_fixedOrderWitnessRot : winCount fixedOrderWitnessRot.play = 5 := by
  rw [winCount_eq_bool_card]
  decide

theorem fixedOrder_and_mixed_winProb_bound :
    (∀ s : FixedOrderStrategy,
      RespectsFixedOrder s.order s.play ∧ winCount s.play ≤ 5 ∧ winProb s.play ≤ 5 / 8) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (play : (Fin 3 → Bool) → (Fin 3 → Bool)),
      RespectsFixedOrder π play → winProb play ≤ 5 / 8) ∧
    (∀ (ι : Type) [Fintype ι] (d : FinDist ι) (s : ι → FixedOrderStrategy),
      expectedWinProb d (fun k => (s k).play) ≤ 5 / 8) ∧
    (RespectsFixedOrder fixedOrderWitness.order fixedOrderWitness.play ∧
      winCount fixedOrderWitness.play = 5 ∧
      winProb fixedOrderWitness.play = 5 / 8) ∧
    (expectedWinProb (uniformDist Bool)
      (fun b => (if b then fixedOrderWitness else fixedOrderWitnessRot).play) = 5 / 8) := by
  have h1 : ∀ s : FixedOrderStrategy,
      RespectsFixedOrder s.order s.play ∧ winCount s.play ≤ 5 ∧ winProb s.play ≤ 5 / 8 := by
    intro s
    have hresp := fixedOrder_respects s
    have hwc := respectsFixedOrder_winCount_le s.order s.play hresp
    exact ⟨hresp, hwc, by simpa using winProb_le_of_winCount_le hwc⟩
  have h2 : ∀ (π : Equiv.Perm (Fin 3)) (play : (Fin 3 → Bool) → (Fin 3 → Bool)),
      RespectsFixedOrder π play → winProb play ≤ 5 / 8 := fun π play hr => by
    simpa using winProb_le_of_winCount_le (respectsFixedOrder_winCount_le π play hr)
  have hwp : winProb fixedOrderWitness.play = 5 / 8 := by
    unfold winProb
    rw [winCount_fixedOrderWitness]
    norm_num
  have hwpRot : winProb fixedOrderWitnessRot.play = 5 / 8 := by
    unfold winProb
    rw [winCount_fixedOrderWitnessRot]
    norm_num
  refine ⟨h1, h2, fun ι _ d s => expectedWinProb_le d _ (5 / 8) fun k => (h1 (s k)).2.2,
    ⟨fixedOrder_respects fixedOrderWitness, winCount_fixedOrderWitness, hwp⟩, ?_⟩
  simpa [apply_ite FixedOrderStrategy.play] using
    expectedWinProb_uniform_bool fixedOrderWitness.play fixedOrderWitnessRot.play (5 / 8) hwp hwpRot

def secondPlayer (first : Fin 3) (reverse : Bool) : Fin 3 :=
  if reverse then first + 2 else first + 1

def thirdPlayer (first : Fin 3) (reverse : Bool) : Fin 3 :=
  if reverse then first + 1 else first + 2

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdaptiveOrderStrategy where
  first : Fin 3
  firstGuess : Bool → Bool
  chooseReverse : Bool → Bool
  secondGuess : Bool → Bool → Bool
  thirdGuess : Bool → Bool → Bool → Bool

def AdaptiveOrderStrategy.second (s : AdaptiveOrderStrategy) (b : Bool) : Fin 3 :=
  secondPlayer s.first (s.chooseReverse b)

def AdaptiveOrderStrategy.third (s : AdaptiveOrderStrategy) (b : Bool) : Fin 3 :=
  thirdPlayer s.first (s.chooseReverse b)

def AdaptiveOrderStrategy.play (s : AdaptiveOrderStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j =>
    if j = s.first then s.firstGuess (x s.first)
    else if j = s.second (x s.first) then
      s.secondGuess (x s.first) (x (s.second (x s.first)))
    else
      s.thirdGuess (x s.first) (x (s.second (x s.first))) (x (s.third (x s.first)))

def FixedOrderStrategy.toAdaptive (s : FixedOrderStrategy) : AdaptiveOrderStrategy where
  first := s.order 0
  firstGuess := s.firstGuess
  chooseReverse := fun _ => decide (s.order 1 = s.order 0 + 2)
  secondGuess := s.secondGuess
  thirdGuess := s.thirdGuess

def adaptiveOrderWitness : AdaptiveOrderStrategy where
  first := 0
  firstGuess := fun _ => false
  chooseReverse := fun x0 => x0
  secondGuess := fun _ _ => false
  thirdGuess := fun x0 xSec _ => xor x0 xSec

def adaptiveOrderWitnessRot : AdaptiveOrderStrategy where
  first := 1
  firstGuess := fun _ => false
  chooseReverse := fun x0 => x0
  secondGuess := fun _ _ => false
  thirdGuess := fun x0 xSec _ => xor x0 xSec

private lemma blindFirst_winCount_le (i₀ : Fin 3)
    (play : (Fin 3 → Bool) → (Fin 3 → Bool))
    (h : ∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀) :
    winCount play ≤ 6 := by
  let mk : Bool → Bool → Bool → (Fin 3 → Bool) := fun b0 b1 b2 j =>
    if j = i₀ then b0 else if j = i₀ + 1 then b1 else b2
  have h10 : i₀ + 1 ≠ i₀ := (by decide : ∀ a : Fin 3, a + 1 ≠ a) i₀
  have h20 : i₀ + 2 ≠ i₀ := (by decide : ∀ a : Fin 3, a + 2 ≠ a) i₀
  have h21 : i₀ + 2 ≠ i₀ + 1 := (by decide : ∀ a : Fin 3, a + 2 ≠ a + 1) i₀
  have hmk0 : ∀ b0 b1 b2, mk b0 b1 b2 i₀ = b0 := fun _ _ _ => by simp [mk]
  have hmk1 : ∀ b0 b1 b2, mk b0 b1 b2 (i₀ + 1) = b1 := fun _ _ _ => by simp [mk, h10]
  have hmk2 : ∀ b0 b1 b2, mk b0 b1 b2 (i₀ + 2) = b2 := fun _ _ _ => by simp [mk, h20, h21]
  have ht0 : ∀ b0 b1 b2, targetBit i₀ (mk b0 b1 b2) = (!b1 && b2) := by
    intro b0 b1 b2
    unfold targetBit
    rw [hmk1, hmk2]
  obtain ⟨u₁, hu₁, hl₁⟩ := losing_of_same_guess_diff_target play i₀
    (mk false false false) (mk false false true)
    (h _ _ (by simp [hmk0])) (by simp [ht0])
  obtain ⟨u₂, hu₂, hl₂⟩ := losing_of_same_guess_diff_target play i₀
    (mk true false false) (mk true false true)
    (h _ _ (by simp [hmk0])) (by simp [ht0])
  have hu₁0 : u₁ i₀ = false := hu₁.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
  have hu₂0 : u₂ i₀ = true := hu₂.elim (fun he => by rw [he, hmk0]) (fun he => by rw [he, hmk0])
  have hd12 : u₁ ≠ u₂ := fun he => by
    have := congrFun he i₀
    rw [hu₁0, hu₂0] at this
    contradiction
  have hcard : ({u₁, u₂} : Finset (Fin 3 → Bool)).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hd12]
  have hsub := winCount_le_sub play {u₁, u₂} fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  omega

private lemma fixedOrder_toAdaptive_play (s : FixedOrderStrategy) :
    s.toAdaptive.play = s.play := by
  have hsec : ∀ b : Bool, s.toAdaptive.second b = s.order 1 := by
    intro b
    unfold AdaptiveOrderStrategy.second secondPlayer FixedOrderStrategy.toAdaptive
    rcases perm_fin3_cases s.order with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp [h1]
    · simp [h1]
  have hthd : ∀ b : Bool, s.toAdaptive.third b = s.order 2 := by
    intro b
    unfold AdaptiveOrderStrategy.third thirdPlayer FixedOrderStrategy.toAdaptive
    rcases perm_fin3_cases s.order with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : s.order 1 ≠ s.order 0 + 2 := by
        rw [h1]
        exact (by decide : ∀ a : Fin 3, a + 1 ≠ a + 2) (s.order 0)
      simp [hne, h2]
    · simp [h1, h2]
  funext x j
  simp only [AdaptiveOrderStrategy.play, FixedOrderStrategy.play, hsec, hthd]
  rfl

private lemma winCount_adaptiveOrderWitness : winCount adaptiveOrderWitness.play = 6 := by
  rw [winCount_eq_bool_card]
  decide

private lemma winCount_adaptiveOrderWitnessRot : winCount adaptiveOrderWitnessRot.play = 6 := by
  rw [winCount_eq_bool_card]
  decide

theorem adaptiveOrder_and_mixed_winProb_bound :
    (∀ s : AdaptiveOrderStrategy,
      (∀ b : Bool, s.second b ≠ s.first ∧ s.third b ≠ s.first ∧ s.third b ≠ s.second b) ∧
      (∀ x y : Fin 3 → Bool, x s.first = y s.first → s.play x s.first = s.play y s.first) ∧
      (∀ x y : Fin 3 → Bool, x s.first = y s.first →
        x (s.second (x s.first)) = y (s.second (x s.first)) →
        s.play x (s.second (x s.first)) = s.play y (s.second (x s.first))) ∧
      winCount s.play ≤ 6 ∧ winProb s.play ≤ 3 / 4) ∧
    (∀ (i₀ : Fin 3) (play : (Fin 3 → Bool) → (Fin 3 → Bool)),
      (∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀) →
      winCount play ≤ 6 ∧ winProb play ≤ 3 / 4) ∧
    (∀ (ι : Type) [Fintype ι] (d : FinDist ι) (s : ι → AdaptiveOrderStrategy),
      expectedWinProb d (fun k => (s k).play) ≤ 3 / 4) ∧
    (∀ s : FixedOrderStrategy, s.toAdaptive.play = s.play) ∧
    (winCount adaptiveOrderWitness.play = 6 ∧
      winProb adaptiveOrderWitness.play = 3 / 4 ∧
      (∀ π : Equiv.Perm (Fin 3), ¬ RespectsFixedOrder π adaptiveOrderWitness.play) ∧
      expectedWinProb (uniformDist Bool)
        (fun b => (if b then adaptiveOrderWitness else adaptiveOrderWitnessRot).play) = 3 / 4) := by
  have h2 : ∀ (i₀ : Fin 3) (play : (Fin 3 → Bool) → (Fin 3 → Bool)),
      (∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀) →
      winCount play ≤ 6 ∧ winProb play ≤ 3 / 4 := by
    intro i₀ play h
    have hwc := blindFirst_winCount_le i₀ play h
    have hwp : winProb play ≤ 3 / 4 := by
      have hle := winProb_le_of_winCount_le hwc
      linarith
    exact ⟨hwc, hwp⟩
  have h1 : ∀ s : AdaptiveOrderStrategy,
      (∀ b : Bool, s.second b ≠ s.first ∧ s.third b ≠ s.first ∧ s.third b ≠ s.second b) ∧
      (∀ x y : Fin 3 → Bool, x s.first = y s.first → s.play x s.first = s.play y s.first) ∧
      (∀ x y : Fin 3 → Bool, x s.first = y s.first →
        x (s.second (x s.first)) = y (s.second (x s.first)) →
        s.play x (s.second (x s.first)) = s.play y (s.second (x s.first))) ∧
      winCount s.play ≤ 6 ∧ winProb s.play ≤ 3 / 4 := by
    intro s
    have hdist : ∀ b : Bool,
        s.second b ≠ s.first ∧ s.third b ≠ s.first ∧ s.third b ≠ s.second b := by
      intro b
      unfold AdaptiveOrderStrategy.second AdaptiveOrderStrategy.third secondPlayer thirdPlayer
      have haux : ∀ (a : Fin 3) (r : Bool),
          (if r then a + 2 else a + 1) ≠ a ∧
          (if r then a + 1 else a + 2) ≠ a ∧
          (if r then a + 1 else a + 2) ≠ (if r then a + 2 else a + 1) := by decide
      exact haux s.first (s.chooseReverse b)
    have hfirst : ∀ x y : Fin 3 → Bool, x s.first = y s.first →
        s.play x s.first = s.play y s.first := by
      intro x y h0
      simp only [AdaptiveOrderStrategy.play, ↓reduceIte, h0]
    have hsecond : ∀ x y : Fin 3 → Bool, x s.first = y s.first →
        x (s.second (x s.first)) = y (s.second (x s.first)) →
        s.play x (s.second (x s.first)) = s.play y (s.second (x s.first)) := by
      intro x y h0 hsec
      have hne := (hdist (x s.first)).1
      simp only [AdaptiveOrderStrategy.play, hne, ↓reduceIte, ← h0, hsec]
    obtain ⟨hwc, hwp⟩ := h2 s.first s.play hfirst
    exact ⟨hdist, hfirst, hsecond, hwc, hwp⟩
  have hwp : winProb adaptiveOrderWitness.play = 3 / 4 := by
    unfold winProb
    rw [winCount_adaptiveOrderWitness]
    norm_num
  have hwpRot : winProb adaptiveOrderWitnessRot.play = 3 / 4 := by
    unfold winProb
    rw [winCount_adaptiveOrderWitnessRot]
    norm_num
  have hnotFixed : ∀ π : Equiv.Perm (Fin 3), ¬ RespectsFixedOrder π adaptiveOrderWitness.play := by
    intro π hresp
    have hle := fixedOrder_and_mixed_winProb_bound.2.1 π adaptiveOrderWitness.play hresp
    linarith
  refine ⟨h1, h2, fun ι _ d s => expectedWinProb_le d _ (3 / 4) fun k => (h1 (s k)).2.2.2.2,
    fixedOrder_toAdaptive_play,
    winCount_adaptiveOrderWitness, hwp, hnotFixed, ?_⟩
  simpa [apply_ite AdaptiveOrderStrategy.play] using
    expectedWinProb_uniform_bool adaptiveOrderWitness.play adaptiveOrderWitnessRot.play
      (3 / 4) hwp hwpRot

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LocalProcessStrategy where
  send : Fin 3 → Bool → Bool → Bool
  guess : Fin 3 → Bool → Bool → Bool

noncomputable def processPlay
    {ω : Fin 3 → (Fin 3 → Bool) → Bool}
    (hω : Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) ω)
    (strat : LocalProcessStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  let a := (hω (fun j => strat.send j (x j))).choose
  fun j => strat.guess j (x j) (ω j a)

def forwardAndReport : LocalProcessStrategy where
  send := fun _ xj _ => xj
  guess := fun _ _ inBit => inBit

def sampleInputWitnessesLose : Fin 3 → Bool :=
  ![false, false, true]

def sampleInputAdaptiveBeatsFixedWitness : Fin 3 → Bool :=
  ![true, true, true]

theorem circleRule_consistent_and_wins_always :
    Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule ∧
    (∀ x : Fin 3 → Bool,
      (circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose = x ∧
      (∀ j : Fin 3,
        circleRule j ((circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose) =
          targetBit j x) ∧
      winsOn x (processPlay circleRule_consistent forwardAndReport x)) ∧
    (winCount (processPlay circleRule_consistent forwardAndReport) = 8 ∧
      winProb (processPlay circleRule_consistent forwardAndReport) = 1) ∧
    (∀ (ι : Type) [Fintype ι] (d : FinDist ι) (s : ι → AdaptiveOrderStrategy),
      expectedWinProb d (fun k => (s k).play) <
        winProb (processPlay circleRule_consistent forwardAndReport)) ∧
    (¬ winsOn sampleInputWitnessesLose (fixedOrderWitness.play sampleInputWitnessesLose) ∧
      ¬ winsOn sampleInputWitnessesLose (adaptiveOrderWitness.play sampleInputWitnessesLose) ∧
      winsOn sampleInputWitnessesLose
        (processPlay circleRule_consistent forwardAndReport sampleInputWitnessesLose) ∧
      ¬ winsOn sampleInputAdaptiveBeatsFixedWitness
        (fixedOrderWitness.play sampleInputAdaptiveBeatsFixedWitness) ∧
      winsOn sampleInputAdaptiveBeatsFixedWitness
        (adaptiveOrderWitness.play sampleInputAdaptiveBeatsFixedWitness)) := by
  have hpoint : ∀ x : Fin 3 → Bool,
      (circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose = x := by
    intro x
    have hspec := (circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose_spec
    exact (hspec.2 x fun _ => rfl).symm
  have hcirc : ∀ x : Fin 3 → Bool, ∀ j : Fin 3,
      circleRule j ((circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose) =
        targetBit j x := by
    intro x j
    rw [hpoint x]
    rfl
  have hwin : ∀ x : Fin 3 → Bool,
      winsOn x (processPlay circleRule_consistent forwardAndReport x) := by
    intro x j
    exact hcirc x j
  have hwc : winCount (processPlay circleRule_consistent forwardAndReport) = 8 := by
    unfold winCount
    have hfilt : (Finset.univ.filter fun x : Fin 3 → Bool =>
        winsOn x (processPlay circleRule_consistent forwardAndReport x)) = Finset.univ :=
      Finset.filter_true_of_mem fun x _ => hwin x
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  have hwp : winProb (processPlay circleRule_consistent forwardAndReport) = 1 := by
    unfold winProb
    rw [hwc]
    norm_num
  refine ⟨circleRule_consistent,
    fun x => ⟨hpoint x, hcirc x, hwin x⟩,
    ⟨hwc, hwp⟩,
    fun ι _ d s => ?_,
    ⟨by decide, by decide, hwin sampleInputWitnessesLose, by decide, by decide⟩⟩
  have hle := adaptiveOrder_and_mixed_winProb_bound.2.2.1 ι d s
  linarith

noncomputable def twoPlayerProcessPlay {I O X A : Fin 2 → Type u}
    {ω : ∀ j : Fin 2, (∀ i, A i) → X j} (hω : Consistent ω)
    (send : ∀ j : Fin 2, I j → X j → A j)
    (guess : ∀ j : Fin 2, I j → X j → O j)
    (x : ∀ j : Fin 2, I j) : ∀ j : Fin 2, O j :=
  let a := (hω (fun j => send j (x j))).choose
  fun j => guess j (x j) (ω j a)

def oneWayBit (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  if j = 1 then a 0 else false

def twoPlayerSwap (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  a (j + 1)

theorem twoPlayer_consistent_admits_fixedOrder :
    (∀ (X A : Fin 2 → Type) (ω : ∀ j : Fin 2, (∀ i, A i) → X j),
      AtMostOneOutcome ω →
        ∃ π : Equiv.Perm (Fin 2),
          (∀ a b : ∀ i, A i, ω (π 0) a = ω (π 0) b) ∧
          (∀ a b : ∀ i, A i, a (π 0) = b (π 0) → ω (π 1) a = ω (π 1) b)) ∧
    (∀ (I O X A : Fin 2 → Type) (ω : ∀ j : Fin 2, (∀ i, A i) → X j) (hω : Consistent ω),
      ∃ π : Equiv.Perm (Fin 2),
        ∀ (send : ∀ j : Fin 2, I j → X j → A j)
          (guess : ∀ j : Fin 2, I j → X j → O j)
          (x y : ∀ j : Fin 2, I j),
          x (π 0) = y (π 0) →
            twoPlayerProcessPlay hω send guess x (π 0) =
              twoPlayerProcessPlay hω send guess y (π 0)) ∧
    (Consistent (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit ∧
      Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit 0 1 ∧
      ¬ Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit 1 0) ∧
    (Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap 0 1 ∧
      Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap 1 0 ∧
      ¬ AtMostOneOutcome (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap) := by
  have hord : ∀ (X A : Fin 2 → Type) (ω : ∀ j : Fin 2, (∀ i, A i) → X j),
      AtMostOneOutcome ω →
        ∃ π : Equiv.Perm (Fin 2),
          (∀ a b : ∀ i, A i, ω (π 0) a = ω (π 0) b) ∧
          (∀ a b : ∀ i, A i, a (π 0) = b (π 0) → ω (π 1) a = ω (π 1) b) := by
    intro X A ω hω
    have hstep : ∀ (j : Fin 2) (a b : ∀ i, A i),
        (∀ i, Influences ω i j → a i = b i) → ω j a = ω j b :=
      fun j a b hon =>
        eq_of_finite_difference ω j Finset.univ a b
          (fun i hi => absurd (Finset.mem_univ i) hi) hon
    by_cases h10 : Influences ω 1 0
    · have h01 : ¬ Influences ω 0 1 := fun h01 => two_events_ordered hω ⟨h01, h10⟩
      let swap01 : Equiv.Perm (Fin 2) :=
        { toFun := fun i => i + 1
          invFun := fun i => i + 1
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      refine ⟨swap01, ?_, ?_⟩
      · intro a b
        refine hstep 1 a b fun i hi => ?_
        fin_cases i
        · exact absurd hi h01
        · exact absurd hi (no_self_influence hω 1)
      · intro a b hab
        refine hstep 0 a b fun i hi => ?_
        fin_cases i
        · exact absurd hi (no_self_influence hω 0)
        · exact hab
    · refine ⟨Equiv.refl (Fin 2), ?_, ?_⟩
      · intro a b
        simp only [Equiv.refl_apply]
        refine hstep 0 a b fun i hi => ?_
        fin_cases i
        · exact absurd hi (no_self_influence hω 0)
        · exact absurd hi h10
      · intro a b hab
        simp only [Equiv.refl_apply] at hab ⊢
        refine hstep 1 a b fun i hi => ?_
        fin_cases i
        · exact hab
        · exact absurd hi (no_self_influence hω 1)
  have hproc : ∀ (I O X A : Fin 2 → Type) (ω : ∀ j : Fin 2, (∀ i, A i) → X j)
      (hω : Consistent ω),
      ∃ π : Equiv.Perm (Fin 2),
        ∀ (send : ∀ j : Fin 2, I j → X j → A j)
          (guess : ∀ j : Fin 2, I j → X j → O j)
          (x y : ∀ j : Fin 2, I j),
          x (π 0) = y (π 0) →
            twoPlayerProcessPlay hω send guess x (π 0) =
              twoPlayerProcessPlay hω send guess y (π 0) := by
    intro I O X A ω hω
    obtain ⟨π, hconst, -⟩ := hord X A ω hω.atMostOneOutcome
    refine ⟨π, fun send guess x y hxy => ?_⟩
    unfold twoPlayerProcessPlay
    rw [hxy, hconst]
  have honeWay : Consistent (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit := by
    intro f
    refine ⟨![f 0 false, f 1 (f 0 false)], ?_, ?_⟩
    · intro j
      fin_cases j <;> rfl
    · intro b hb
      funext j
      fin_cases j
      · exact hb 0
      · have h0 : b 0 = f 0 false := hb 0
        simpa [oneWayBit, h0] using hb 1
  have hswap01 : Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool)
      twoPlayerSwap 0 1 := ⟨fun _ => false, true, by decide⟩
  have hswap10 : Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool)
      twoPlayerSwap 1 0 := ⟨fun _ => false, true, by decide⟩
  exact ⟨hord, hproc,
    ⟨honeWay, ⟨fun _ => false, true, by decide⟩, by rintro ⟨a, x, h⟩; exact h rfl⟩,
    ⟨hswap01, hswap10, fun h => two_events_ordered h ⟨hswap01, hswap10⟩⟩⟩

end PhysProof.Pregeometry.CausalOrderGame

assert_pure_kernel PhysProof.Pregeometry.CausalOrderGame.fixedOrder_and_mixed_winProb_bound
assert_pure_kernel PhysProof.Pregeometry.CausalOrderGame.adaptiveOrder_and_mixed_winProb_bound
assert_pure_kernel PhysProof.Pregeometry.CausalOrderGame.circleRule_consistent_and_wins_always
assert_pure_kernel PhysProof.Pregeometry.CausalOrderGame.twoPlayer_consistent_admits_fixedOrder
assert_statement_coupled PhysProof.Pregeometry.CausalOrderGame.fixedOrder_and_mixed_winProb_bound
  [PhysProof.Pregeometry.CausalOrderGame.FixedOrderStrategy,
   PhysProof.Pregeometry.CausalOrderGame.RespectsFixedOrder,
   PhysProof.Pregeometry.CausalOrderGame.winProb,
   PhysProof.Pregeometry.CausalOrderGame.expectedWinProb]
assert_statement_coupled PhysProof.Pregeometry.CausalOrderGame.adaptiveOrder_and_mixed_winProb_bound
  [PhysProof.Pregeometry.CausalOrderGame.AdaptiveOrderStrategy,
   PhysProof.Pregeometry.CausalOrderGame.winProb,
   PhysProof.Pregeometry.CausalOrderGame.expectedWinProb]
assert_statement_coupled PhysProof.Pregeometry.CausalOrderGame.circleRule_consistent_and_wins_always
  [PhysProof.Pregeometry.CausalOrderFromBits.circleRule,
   PhysProof.Pregeometry.CausalOrderFromBits.Consistent,
   PhysProof.Pregeometry.CausalOrderGame.processPlay,
   PhysProof.Pregeometry.CausalOrderGame.winProb]
assert_statement_coupled PhysProof.Pregeometry.CausalOrderGame.twoPlayer_consistent_admits_fixedOrder
  [PhysProof.Pregeometry.CausalOrderFromBits.AtMostOneOutcome,
   PhysProof.Pregeometry.CausalOrderFromBits.Consistent,
   PhysProof.Pregeometry.CausalOrderGame.twoPlayerProcessPlay]
