import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.ENNReal.Real
import PhysProof.Physics.Gravity.BentSlices
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal

/-! Entropy of a Room Bounded by Its Walls — If entropy is subadditive, equal for bent slices, places and frames, and at most S₀ in any part of an ε-cell, assumed, a whole box holds at most S₀ per started ε-square of wall. Casini (2002). -/

open Set PhysProof.Gravity.BentSlices
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.CellEntropyBound

abbrev Space := EuclideanSpace ℝ (Fin 3)

def event (t : ℝ) (x : Space) : Fin 4 → ℝ := Fin.cons t fun j => x j

def slice (τ : Space → ℝ) (X : Set Space) : Set (Fin 4 → ℝ) := (fun x => event (τ x) x) '' X

def room (L : Fin 3 → ℝ) : Set Space := {x | ∀ j, 0 < x j ∧ x j < L j}

def cell (ε : ℝ) : Set Space := {x | ∀ j, 0 ≤ x j ∧ x j < ε}

def Spacelike (a b : Fin 4 → ℝ) : Prop := 0 < lorentzInner (a - b) (a - b)

def boostAlong (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update (Function.update e 0 (Real.cosh η * e 0 + Real.sinh η * e i.succ))
    i.succ (Real.sinh η * e 0 + Real.cosh η * e i.succ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsCellEntropy (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (ε : ℝ) (S₀ : ℝ≥0∞) : Prop where
  subadditive : ∀ A B, (∀ a ∈ A, ∀ b ∈ B, Spacelike a b) → S (A ∪ B) ≤ S A + S B
  bending : ∀ (X : Set Space) (τ : Space → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ →
    (∀ z ∈ frontier X, τ z = 0) → S (slice τ X) = S (slice 0 X)
  shift : ∀ a A, S ((· + a) '' A) = S A
  cell_le : ∀ A ⊆ slice 0 (cell ε), S A ≤ S₀

def BoostInvariant (S : Set (Fin 4 → ℝ) → ℝ≥0∞) : Prop :=
  ∀ i η A, S (boostAlong i η '' A) = S A

theorem event_zero (t : ℝ) (x : Space) : event t x 0 = t := rfl

theorem event_succ (t : ℝ) (x : Space) (j : Fin 3) : event t x j.succ = x j := rfl

theorem boostAlong_zero (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) :
    boostAlong i η e 0 = Real.cosh η * e 0 + Real.sinh η * e i.succ := by
  simp [boostAlong, Function.update_of_ne (Fin.succ_ne_zero i).symm]

theorem boostAlong_self (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) :
    boostAlong i η e i.succ = Real.sinh η * e 0 + Real.cosh η * e i.succ := by
  simp [boostAlong]

attribute [local simp] event_zero event_succ boostAlong_zero boostAlong_self

theorem boostAlong_other {i j : Fin 3} (h : j ≠ i) (η : ℝ) (e : Fin 4 → ℝ) :
    boostAlong i η e j.succ = e j.succ := by
  simp [boostAlong, Function.update_of_ne, Fin.succ_ne_zero, h]

theorem mem_slice_zero {X : Set Space} {e : Fin 4 → ℝ} :
    e ∈ slice 0 X ↔ e 0 = 0 ∧ WithLp.toLp 2 (fun j => e j.succ) ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨h0, hX⟩
    refine ⟨_, hX, ?_⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h0.symm
    · rfl

theorem lorentzInner_event_sub (s t : ℝ) (x y : Space) :
    lorentzInner (event s x - event t y) (event s x - event t y) =
      ‖x - y‖ ^ 2 - (s - t) ^ 2 := by
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [lorentzInner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1, h2, h3]
  simp only [Pi.sub_apply, event_zero, event_succ, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

theorem spacelike_event_iff (s t : ℝ) (x y : Space) :
    Spacelike (event s x) (event t y) ↔ |s - t| < ‖x - y‖ := by
  rw [Spacelike, lorentzInner_event_sub, sub_pos, sq_lt_sq, abs_of_nonneg (norm_nonneg (x - y))]

theorem le_card_mul_of_covered {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {S₀ : ℝ≥0∞}
    (hS : ∀ A B, (∀ a ∈ A, ∀ b ∈ B, Spacelike a b) → S (A ∪ B) ≤ S A + S B)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {P : ι → Set (Fin 4 → ℝ)}
    (hP : ∀ k ∈ s, ∀ B ⊆ P k, S B ≤ S₀) {A : Set (Fin 4 → ℝ)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Spacelike a b) (hcov : A ⊆ ⋃ k ∈ s, P k) :
    S A ≤ s.card * S₀ := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing A with
  | singleton k =>
    simpa using hP k (Finset.mem_singleton_self k) A (by simpa using hcov)
  | cons k s hk hs ih =>
    have h1 := hP k (Finset.mem_cons_self k s) (A ∩ P k) inter_subset_right
    have h2 := ih (fun j hj => hP j (Finset.mem_cons_of_mem hj)) (A := A \ P k)
      (fun a ha b hb => hA a ha.1 b hb.1) (fun a ha => by
        have := hcov ha.1
        simp only [Finset.mem_cons, mem_iUnion, exists_prop] at this ⊢
        obtain ⟨j, rfl | hj, hj'⟩ := this
        · exact absurd hj' ha.2
        · exact ⟨j, hj, hj'⟩)
    have h3 := hS (A ∩ P k) (A \ P k) fun a ha b hb =>
      hA a ha.1 b hb.1 fun h => hb.2 (h ▸ ha.2)
    rw [inter_union_sdiff] at h3
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h3.trans (add_le_add h1 h2)

def wallDistance (L : Fin 3 → ℝ) (x : Space) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => min (x j) (L j - x j)

theorem wallDistance_le (L : Fin 3 → ℝ) (x : Space) (j : Fin 3) :
    wallDistance L x ≤ min (x j) (L j - x j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem exists_wallDistance_eq (L : Fin 3 → ℝ) (x : Space) :
    ∃ j, wallDistance L x = min (x j) (L j - x j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun j => min (x j) (L j - x j)
  exact ⟨j, hj⟩

theorem slowerThanLight_wallDistance (L : Fin 3 → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    SlowerThanLight v fun x => v * wallDistance L x := by
  have key : ∀ x y : Space, wallDistance L x - wallDistance L y ≤ ‖x - y‖ := fun x y => by
    obtain ⟨j, hj⟩ := exists_wallDistance_eq L y
    have h1 := wallDistance_le L x j
    have h2 : |x j - y j| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
    have h3 := abs_le.mp h2
    rw [hj]
    rcases min_choice (y j) (L j - y j) with h | h <;> rw [h]
    · linarith [h1.trans (min_le_left _ _)]
    · linarith [h1.trans (min_le_right _ _)]
  intro x y
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, key x y⟩) hv
  have := key y x
  rw [norm_sub_rev] at this
  linarith

theorem isOpen_room (L : Fin 3 → ℝ) : IsOpen (room L) := by
  have h : room L = ⋂ j, {x : Space | 0 < x j} ∩ {x | x j < L j} := by
    ext x
    simp [room]
  rw [h]
  refine isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const ?_).inter
    (isOpen_lt ?_ continuous_const) <;> fun_prop

theorem continuous_wallDistance (L : Fin 3 → ℝ) : Continuous (wallDistance L) := by
  simpa using (slowerThanLight_wallDistance L zero_le_one).continuous

theorem wallDistance_pos_iff {L : Fin 3 → ℝ} {x : Space} : 0 < wallDistance L x ↔ x ∈ room L := by
  simp [wallDistance, room, Finset.lt_inf'_iff]

theorem wallDistance_frontier (L : Fin 3 → ℝ) : ∀ z ∈ frontier (room L), wallDistance L z = 0 := by
  intro z hz
  rw [(isOpen_room L).frontier_eq] at hz
  refine le_antisymm (not_lt.mp fun h => hz.2 (wallDistance_pos_iff.mp h)) ?_
  exact closure_minimal (fun x hx => (wallDistance_pos_iff.mpr hx).le)
    (isClosed_le continuous_const (continuous_wallDistance L)) hz.1

def strip (v : ℝ) (L : Fin 3 → ℝ) (ε : ℝ) (i : Fin 3) (k : Fin 3 → ℕ) : Set (Fin 4 → ℝ) :=
  {e | e 0 = v * e i.succ ∧ 0 < e i.succ ∧ e i.succ < L i ∧
    ∀ j ≠ i, k j * ε ≤ e j.succ ∧ e j.succ < (k j + 1) * ε}

def farStrip (v : ℝ) (L : Fin 3 → ℝ) (ε : ℝ) (i : Fin 3) (k : Fin 3 → ℕ) : Set (Fin 4 → ℝ) :=
  {e | e 0 = v * (L i - e i.succ) ∧ 0 < e i.succ ∧ e i.succ < L i ∧
    ∀ j ≠ i, k j * ε ≤ e j.succ ∧ e j.succ < (k j + 1) * ε}

section Strips

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {L : Fin 3 → ℝ} {η : ℝ}

theorem entropy_le_of_mapsTo (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S) (i : Fin 3)
    (η : ℝ) (a b : Fin 4 → ℝ) {A : Set (Fin 4 → ℝ)}
    (h : ∀ e ∈ A, boostAlong i η (e + a) + b ∈ slice 0 (cell ε)) : S A ≤ S₀ := by
  rw [← hS.shift a A, ← hB i η, ← hS.shift b]
  refine hS.cell_le _ ?_
  rintro _ ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, rfl⟩
  exact h e he

theorem entropy_strip_le (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S)
    (i : Fin 3) (hη : L i < ε * Real.cosh η) (k : Fin 3 → ℕ) :
    ∀ A ⊆ strip (Real.tanh η) L ε i k, S A ≤ S₀ := by
  intro A hA
  have hc := Real.cosh_pos η
  refine entropy_le_of_mapsTo hS hB i (-η) 0
    (Fin.cons 0 fun j => if j = i then 0 else -(k j * ε)) fun e he => ?_
  obtain ⟨h0, hi, hi', hj⟩ := hA he
  have h1 : Real.cosh η * e 0 = Real.sinh η * e i.succ := by
    rw [h0, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h2 : Real.cosh η * (Real.cosh η * e i.succ - Real.sinh η * e 0) = e i.succ := by
    linear_combination (e i.succ) * Real.cosh_sq_sub_sinh_sq η - Real.sinh η * h1
  rw [mem_slice_zero]
  refine ⟨by simp [h1], fun j => ?_⟩
  by_cases hji : j = i
  · subst hji
    simp only [add_zero, Pi.add_apply, boostAlong_self, Real.sinh_neg, Real.cosh_neg,
      Fin.cons_succ, ite_true]
    constructor
    · by_contra hneg
      push Not at hneg
      nlinarith
    · by_contra hneg
      push Not at hneg
      nlinarith
  · simp only [add_zero, Pi.add_apply, boostAlong_other hji, Fin.cons_succ, ite_eq_right hji]
    constructor <;> linarith [(hj j hji).1, (hj j hji).2]

theorem entropy_farStrip_le (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S)
    (i : Fin 3) (hη : L i < ε * Real.cosh η) (k : Fin 3 → ℕ) :
    ∀ A ⊆ farStrip (Real.tanh η) L ε i k, S A ≤ S₀ := by
  intro A hA
  have hc := Real.cosh_pos η
  refine entropy_le_of_mapsTo hS hB i η (Fin.cons 0 fun j => if j = i then -L i else 0)
    (Fin.cons 0 fun j => if j = i then ε else -(k j * ε)) fun e he => ?_
  obtain ⟨h0, hi, hi', hj⟩ := hA he
  have h1 : Real.cosh η * e 0 = Real.sinh η * (L i - e i.succ) := by
    rw [h0, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h2 : Real.cosh η * (Real.cosh η * (L i - e i.succ) - Real.sinh η * e 0) =
      L i - e i.succ := by
    linear_combination (L i - e i.succ) * Real.cosh_sq_sub_sinh_sq η - Real.sinh η * h1
  rw [mem_slice_zero]
  refine ⟨by simp [h1]; ring, fun j => ?_⟩
  by_cases hji : j = i
  · subst hji
    simp only [Pi.add_apply, boostAlong_self, Fin.cons_succ, Fin.cons_zero, ite_true, add_zero]
    constructor
    · by_contra hneg
      push Not at hneg
      nlinarith
    · by_contra hneg
      push Not at hneg
      nlinarith
  · simp only [Pi.add_apply, boostAlong_other hji, Fin.cons_succ, ite_eq_right hji, add_zero]
    constructor <;> linarith [(hj j hji).1, (hj j hji).2]

theorem exists_boost (hε : 0 < ε) (hL : ∀ j, 0 < L j) :
    ∃ η : ℝ, 0 ≤ η ∧ ∀ j, L j < ε * Real.cosh η := by
  refine ⟨(L 0 + L 1 + L 2) / ε, by have := hL 0; have := hL 1; have := hL 2; positivity, ?_⟩
  set M := (L 0 + L 1 + L 2) / ε with hM
  have h0 : 0 ≤ M := by have := hL 0; have := hL 1; have := hL 2; positivity
  have h1 : M < Real.cosh M := (Real.self_le_sinh_iff.mpr h0).trans_lt (Real.sinh_lt_cosh M)
  have h2 : ε * M = L 0 + L 1 + L 2 := by rw [hM]; field_simp
  have h3 := mul_lt_mul_of_pos_left h1 hε
  intro j
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [hL 0, hL 1, hL 2]

def wallCells (L : Fin 3 → ℝ) (ε : ℝ) (i : Fin 3) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun j => if j = i then {0} else Finset.range ⌈L j / ε⌉₊

def wallCount (L : Fin 3 → ℝ) (ε : ℝ) : ℕ :=
  2 * (⌈L 1 / ε⌉₊ * ⌈L 2 / ε⌉₊ + ⌈L 0 / ε⌉₊ * ⌈L 2 / ε⌉₊ + ⌈L 0 / ε⌉₊ * ⌈L 1 / ε⌉₊)

theorem floor_mem_wallCells (hε : 0 < ε) {x : Space} (hx : x ∈ room L) (i : Fin 3) :
    (fun j => if j = i then 0 else ⌊x j / ε⌋₊) ∈ wallCells L ε i := by
  rw [wallCells, Fintype.mem_piFinset]
  intro j
  by_cases h : j = i
  · simp [h]
  · simp only [h, ite_false, Finset.mem_range]
    refine (Nat.floor_lt (div_nonneg (hx j).1.le hε.le)).mpr ?_
    exact (div_lt_div_of_pos_right (hx j).2 hε).trans_le (Nat.le_ceil _)

theorem mem_floor_cell (hε : 0 < ε) {y : ℝ} (hy : 0 < y) :
    (⌊y / ε⌋₊ : ℝ) * ε ≤ y ∧ y < (⌊y / ε⌋₊ + 1) * ε :=
  ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hy.le hε.le)),
    (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)⟩

theorem entropy_room_le (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S) (hε : 0 < ε)
    (hL : ∀ j, 0 < L j) : S (slice 0 (room L)) ≤ wallCount L ε * S₀ := by
  obtain ⟨η, hη, hcosh⟩ := exists_boost hε hL
  have hv0 : 0 ≤ Real.tanh η := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hη) (Real.cosh_pos η).le
  have hv1 : Real.tanh η < 1 := Real.tanh_lt_one η
  have hτ := slowerThanLight_wallDistance L hv0
  rw [← hS.bending (room L) _ _ hv1 hτ fun z hz => by simp [wallDistance_frontier L z hz]]
  set τ : Space → ℝ := fun x => Real.tanh η * wallDistance L x with hτdef
  let s : Finset (Σ _ : Fin 3 × Bool, Fin 3 → ℕ) :=
    (Finset.univ : Finset (Fin 3 × Bool)).sigma fun p => wallCells L ε p.1
  let P : (Σ _ : Fin 3 × Bool, Fin 3 → ℕ) → Set (Fin 4 → ℝ) := fun p =>
    if p.1.2 then strip (Real.tanh η) L ε p.1.1 p.2 else farStrip (Real.tanh η) L ε p.1.1 p.2
  have hcard : s.card = wallCount L ε := by
    simp only [s, Finset.card_sigma, wallCells, Fintype.card_piFinset, wallCount,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.prod_univ_three, Fintype.sum_bool]
    simp
    ring
  have hroom : (WithLp.toLp 2 fun j => L j / 2 : Space) ∈ room L := fun j => by
    have := hL j
    constructor <;> simp <;> linarith
  have hne : s.Nonempty :=
    ⟨⟨(0, true), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, floor_mem_wallCells hε hroom 0⟩⟩
  rw [← hcard]
  refine le_card_mul_of_covered hS.subadditive hne (P := P) ?_ ?_ ?_
  · rintro ⟨⟨i, _ | _⟩, k⟩ -
    · simpa [P] using entropy_farStrip_le hS hB i (hcosh i) k
    · simpa [P] using entropy_strip_le hS hB i (hcosh i) k
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rw [spacelike_event_iff]
    exact (hτ x y).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hv1)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := exists_wallDistance_eq L x
    have hcells : ∀ j ≠ i, ((if j = i then 0 else ⌊x j / ε⌋₊ : ℕ) : ℝ) * ε ≤ x j ∧
        x j < ((if j = i then 0 else ⌊x j / ε⌋₊ : ℕ) + 1) * ε := fun j hj => by
      simpa [hj] using mem_floor_cell hε (hx j).1
    simp only [mem_iUnion, exists_prop]
    rcases min_choice (x i) (L i - x i) with h | h
    · exact ⟨⟨(i, true), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, floor_mem_wallCells hε hx i⟩,
        by simp [hτdef, hi, h], (hx i).1, (hx i).2, hcells⟩
    · exact ⟨⟨(i, false), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, floor_mem_wallCells hε hx i⟩,
        by simp [hτdef, hi, h], (hx i).1, (hx i).2, hcells⟩

def wallArea (L : Fin 3 → ℝ) : ℝ := 2 * (L 1 * L 2 + L 0 * L 2 + L 0 * L 1)

theorem wallCount_le (hε : 0 < ε) (hL : ∀ j, ε ≤ L j) :
    (wallCount L ε : ℝ) ≤ 4 * wallArea L / ε ^ 2 := by
  have h : ∀ j, (⌈L j / ε⌉₊ : ℝ) ≤ 2 * (L j / ε) := fun j => by
    have h1 : 1 ≤ L j / ε := (one_le_div hε).mpr (hL j)
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans h1)).le]
  have h2 : ∀ i j, (⌈L i / ε⌉₊ : ℝ) * ⌈L j / ε⌉₊ ≤ 4 * (L i * L j) / ε ^ 2 := fun i j => by
    have h1 : 0 ≤ 2 * (L i / ε) := (Nat.cast_nonneg _).trans (h i)
    refine (mul_le_mul (h i) (h j) (Nat.cast_nonneg _) h1).trans_eq ?_
    field_simp
    ring
  rw [wallCount, wallArea]
  push_cast
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h2 1 2) (h2 0 2)) (h2 0 1))
    zero_le_two).trans_eq ?_
  ring

theorem entropy_room_le_area (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S) (hε : 0 < ε)
    (hL : ∀ j, ε ≤ L j) :
    S (slice 0 (room L)) ≤ ENNReal.ofReal (4 * wallArea L / ε ^ 2) * S₀ := by
  refine (entropy_room_le hS hB hε fun j => hε.trans_le (hL j)).trans ?_
  gcongr
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (wallCount_le hε hL)

end Strips

assert_no_sorry entropy_room_le
assert_pure_kernel entropy_room_le
assert_pure_kernel entropy_room_le_area

end PhysProof.Gravity.CellEntropyBound
