import Mathlib.Analysis.SpecialFunctions.Arcosh
import PhysProof.Physics.Gravity.CellEntropyExamples

/-! How Fast Must the Frames Move — If a cell holds at most S₀ only in frames up to stretch factor Γ, assumed, a box holds S₀ per ε-square of wall for each layer of depth εΓ. An example with growth like the volume shows that Γ is needed. -/

open Set MeasureTheory PhysProof.Gravity.BentSlices PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyExamples
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.CellEntropyLimitedFrames

attribute [local simp] event_zero event_succ boostAlong_zero boostAlong_self

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsCellEntropyUpTo (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (ε : ℝ) (S₀ : ℝ≥0∞) (Γ : ℝ) :
    Prop where
  subadditive : ∀ A B, (∀ a ∈ A, ∀ b ∈ B, Spacelike a b) → S (A ∪ B) ≤ S A + S B
  bending : ∀ (X : Set Space) (τ : Space → ℝ) (v : ℝ), v < 1 → SlowerThanLight v τ →
    (∀ z ∈ frontier X, τ z = 0) → S (slice τ X) = S (slice 0 X)
  cell_le : ∀ (i : Fin 3) (η : ℝ), Real.cosh η ≤ Γ → ∀ (a : Fin 4 → ℝ), ∀ A ⊆ slice 0 (cell ε),
    S ((· + a) '' (boostAlong i η '' A)) ≤ S₀

theorem isCellEntropyUpTo_of_boostInvariant {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞}
    (hS : IsCellEntropy S ε S₀) (hB : BoostInvariant S) (Γ : ℝ) :
    IsCellEntropyUpTo S ε S₀ Γ where
  subadditive := hS.subadditive
  bending := hS.bending
  cell_le i η _ a A hA := by
    rw [hS.shift, hB]
    exact hS.cell_le A hA

def tile (v c lo w ε : ℝ) (i : Fin 3) (k : Fin 3 → ℕ) : Set (Fin 4 → ℝ) :=
  {e | e 0 = v * (e i.succ - c) ∧ lo ≤ e i.succ ∧ e i.succ ≤ lo + w ∧
    ∀ j ≠ i, k j * ε ≤ e j.succ ∧ e j.succ < (k j + 1) * ε}

section

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {Γ : ℝ}

theorem entropy_tile_le (hS : IsCellEntropyUpTo S ε S₀ Γ) {η w : ℝ} (hη : Real.cosh η ≤ Γ)
    (hw : w < ε * Real.cosh η) (c lo : ℝ) (i : Fin 3) (k : Fin 3 → ℕ) :
    ∀ A ⊆ tile (Real.tanh η) c lo w ε i k, S A ≤ S₀ := by
  intro A hA
  have hc := Real.cosh_pos η
  let a : Fin 4 → ℝ := Fin.cons (Real.tanh η * (lo - c)) fun j => if j = i then lo else k j * ε
  let A' : Set (Fin 4 → ℝ) := {e | e ∈ slice 0 (cell ε) ∧ boostAlong i η e + a ∈ A}
  have h : (· + a) '' (boostAlong i η '' A') = A := by
    ext e
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact hf.2
    · intro he
      obtain ⟨h0, h1, h2, h3⟩ := hA he
      let f : Fin 4 → ℝ := Fin.cons 0 fun j =>
        if j = i then (e i.succ - lo) / Real.cosh η else e j.succ - k j * ε
      have hfe : boostAlong i η f + a = e := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Pi.add_apply, boostAlong_zero, f, a, Fin.cons_zero, Fin.cons_succ, ite_true,
            h0, Real.tanh_eq_sinh_div_cosh]
          field_simp
          ring
        · by_cases hj : j = i
          · subst hj
            simp only [Pi.add_apply, boostAlong_self, f, a, Fin.cons_zero, Fin.cons_succ, ite_true]
            field_simp
            ring
          · simp [boostAlong_other hj, f, a, hj]
      refine ⟨_, ⟨f, ⟨mem_slice_zero.mpr ⟨rfl, fun j => ?_⟩, hfe ▸ he⟩, rfl⟩, hfe⟩
      by_cases hj : j = i
      · subst hj
        simp only [f, Fin.cons_succ, ite_true]
        refine ⟨div_nonneg (by linarith) hc.le, (div_lt_iff₀ hc).mpr (by linarith)⟩
      · simp only [f, Fin.cons_succ, hj, ite_false]
        constructor <;> linarith [(h3 j hj).1, (h3 j hj).2]
  rw [← h]
  exact hS.cell_le i η hη a A' fun e he => he.1

end

def wave (w d : ℝ) : ℝ := |d - 2 * w * round (d / (2 * w))|

theorem wave_le {w : ℝ} (hw : 0 < w) (d : ℝ) (z : ℤ) : wave w d ≤ |d - 2 * w * z| := by
  have h := round_le (d / (2 * w)) z
  have e : ∀ y : ℝ, |d - 2 * w * y| = 2 * w * |d / (2 * w) - y| := fun y => by
    rw [← abs_of_pos (by positivity : 0 < 2 * w), ← abs_mul, abs_of_pos (by positivity : 0 < 2 * w)]
    congr 1
    field_simp
  rw [wave, e, e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem wave_sub_le {w : ℝ} (hw : 0 < w) (a b : ℝ) : |wave w a - wave w b| ≤ |a - b| := by
  have key : ∀ a b, wave w a - wave w b ≤ |a - b| := fun a b => by
    have h1 := wave_le hw a (round (b / (2 * w)))
    have h2 := abs_sub_le a b (2 * w * round (b / (2 * w)))
    have h3 : wave w b = |b - 2 * w * round (b / (2 * w))| := rfl
    linarith
  refine abs_le.mpr ⟨?_, key a b⟩
  have := key b a
  rw [abs_sub_comm] at this
  linarith

theorem wave_zero {w : ℝ} : wave w 0 = 0 := by simp [wave]

theorem exists_layer {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    ∃ n : ℕ, n * w ≤ d ∧ d ≤ (n + 1) * w ∧
      wave w d = if Even n then d - n * w else (n + 1) * w - d := by
  have h1 := abs_sub_round (d / (2 * w))
  set z := round (d / (2 * w)) with hz
  have h2 : |d - 2 * w * z| ≤ w := by
    have e : d - 2 * w * z = 2 * w * (d / (2 * w) - z) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * w)]
    nlinarith
  obtain ⟨h3, h4⟩ := abs_le.mp h2
  have hz0 : 0 ≤ z := by
    by_contra hneg
    have h5 : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    nlinarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz0
  have hmz : (z : ℝ) = m := by rw [hm]; rfl
  have hwave : wave w d = |d - 2 * w * m| := by rw [wave, ← hz, hmz]
  rw [hmz] at h3 h4
  rcases le_or_gt (2 * w * m) d with h | h
  · refine ⟨2 * m, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · rw [hwave, abs_of_nonneg (by linarith), ite_eq_left (even_two_mul m)]
      push_cast
      ring
  · have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h5 | h5
      · rw [h5] at h
        norm_num at h
        linarith
      · exact h5
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    push_cast at h h3 h4 hwave
    refine ⟨2 * l + 1, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · have hodd : ¬ Even (2 * l + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one l
      rw [hwave, abs_of_neg (by linarith), ite_eq_right hodd]
      push_cast
      ring

section

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {Γ : ℝ} {L : Fin 3 → ℝ}

def layerTile (η : ℝ) (L : Fin 3 → ℝ) (w ε : ℝ) (i : Fin 3) (near : Bool) (k : Fin 3 → ℕ) (n : ℕ) :
    Set (Fin 4 → ℝ) :=
  if near then
    if Even n then tile (Real.tanh η) (n * w) (n * w) w ε i k
    else tile (Real.tanh (-η)) ((n + 1) * w) (n * w) w ε i k
  else
    if Even n then tile (Real.tanh (-η)) (L i - n * w) (L i - (n + 1) * w) w ε i k
    else tile (Real.tanh η) (L i - (n + 1) * w) (L i - (n + 1) * w) w ε i k

theorem entropy_layerTile_le (hS : IsCellEntropyUpTo S ε S₀ Γ) {η w : ℝ} (hη : Real.cosh η ≤ Γ)
    (hw : w < ε * Real.cosh η) (i : Fin 3) (near : Bool) (k : Fin 3 → ℕ) (n : ℕ) :
    ∀ A ⊆ layerTile η L w ε i near k n, S A ≤ S₀ := by
  have hη' : Real.cosh (-η) ≤ Γ := by rwa [Real.cosh_neg]
  have hw' : w < ε * Real.cosh (-η) := by rwa [Real.cosh_neg]
  unfold layerTile
  split_ifs
  · exact entropy_tile_le hS hη hw _ _ i k
  · exact entropy_tile_le hS hη' hw' _ _ i k
  · exact entropy_tile_le hS hη' hw' _ _ i k
  · exact entropy_tile_le hS hη hw _ _ i k

theorem entropy_room_le_layers_of_nonneg (hS : IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε)
    (hL : ∀ j, 0 < L j) {η w : ℝ} (hη0 : 0 ≤ η) (hη : Real.cosh η ≤ Γ) (hw : 0 < w)
    (hwη : w < ε * Real.cosh η) {N : ℕ} {l : Fin 3} (hN : L l < 2 * (N * w)) :
    S (slice 0 (room L)) ≤ (wallCount L ε * N : ℕ) * S₀ := by
  have hv0 : 0 ≤ Real.tanh η := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hη0) (Real.cosh_pos η).le
  have hv1 : Real.tanh η < 1 := Real.tanh_lt_one η
  set τ : Space → ℝ := fun x => Real.tanh η * wave w (wallDistance L x) with hτdef
  have hτ : SlowerThanLight (Real.tanh η) τ := fun x y => by
    have h1 := slowerThanLight_wallDistance L zero_le_one x y
    simp only [one_mul] at h1
    rw [hτdef, ← mul_sub, abs_mul, abs_of_nonneg hv0]
    exact mul_le_mul_of_nonneg_left ((wave_sub_le hw _ _).trans h1) hv0
  rw [← hS.bending (room L) _ _ hv1 hτ fun z hz => by
    simp [hτdef, wallDistance_frontier L z hz, wave_zero]]
  have hdepth : ∀ x ∈ room L, wallDistance L x < N * w := fun x hx => by
    have h1 := wallDistance_le L x l
    have h2 := min_le_left (x l) (L l - x l)
    have h3 := min_le_right (x l) (L l - x l)
    linarith
  let s : Finset (Σ _ : Σ _ : Fin 3 × Bool, Fin 3 → ℕ, ℕ) :=
    ((Finset.univ : Finset (Fin 3 × Bool)).sigma fun p => wallCells L ε p.1).sigma
      fun _ => Finset.range N
  let P : (Σ _ : Σ _ : Fin 3 × Bool, Fin 3 → ℕ, ℕ) → Set (Fin 4 → ℝ) := fun p =>
    layerTile η L w ε p.1.1.1 p.1.1.2 p.1.2 p.2
  have hcard : s.card = wallCount L ε * N := by
    have h : ((Finset.univ : Finset (Fin 3 × Bool)).sigma fun p => wallCells L ε p.1).card =
        wallCount L ε := by
      simp only [Finset.card_sigma, wallCells, Fintype.card_piFinset, wallCount,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.prod_univ_three, Fintype.sum_bool]
      simp
      ring
    rw [Finset.card_sigma, Finset.sum_const, Finset.card_range, smul_eq_mul, h]
  have hroom : (WithLp.toLp 2 fun j => L j / 2 : Space) ∈ room L := fun j => by
    have := hL j
    constructor <;> simp <;> linarith
  have hlayer : ∀ x ∈ room L, ∀ n : ℕ, n * w ≤ wallDistance L x → n < N := fun x hx n hn => by
    have h1 := hn.trans_lt (hdepth x hx)
    exact_mod_cast lt_of_mul_lt_mul_right h1 hw.le
  have hN0 : 0 < N := by
    refine hlayer _ hroom 0 ?_
    simpa using (wallDistance_pos_iff.mpr hroom).le
  have hne : s.Nonempty :=
    ⟨⟨⟨(0, true), _⟩, 0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, floor_mem_wallCells hε hroom 0⟩, Finset.mem_range.mpr hN0⟩⟩
  rw [← hcard]
  refine le_card_mul_of_covered hS.subadditive hne (P := P) ?_ ?_ ?_
  · rintro ⟨⟨⟨i, near⟩, k⟩, n⟩ -
    exact entropy_layerTile_le hS hη hwη i near k n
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
    obtain ⟨n, hn1, hn2, hn3⟩ := exists_layer hw (wallDistance_pos_iff.mpr hx)
    have hnN := hlayer x hx n hn1
    simp only [mem_iUnion, exists_prop]
    refine ⟨⟨⟨(i, decide (wallDistance L x = x i)), _⟩, n⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, floor_mem_wallCells hε hx i⟩,
        Finset.mem_range.mpr hnN⟩, ?_⟩
    simp only [P, layerTile]
    by_cases hnear : wallDistance L x = x i
    · rw [hnear] at hn1 hn2 hn3
      by_cases hev : Even n
      · simp only [hnear, decide_true, hev, ite_true]
        simp only [hev, ite_true] at hn3
        refine ⟨?_, ?_, ?_, hcells⟩
        · simp [hτdef, hnear, hn3]
        · simpa using hn1
        · simp only [event_succ]
          linarith
      · simp only [hnear, decide_true, hev, ite_true, ite_false]
        simp only [hev, ite_false] at hn3
        refine ⟨?_, ?_, ?_, hcells⟩
        · simp only [event_zero, event_succ, hτdef, hnear, hn3, Real.tanh_neg]
          ring
        · simpa using hn1
        · simp only [event_succ]
          linarith
    · have hfar : wallDistance L x = L i - x i := by
        rcases min_choice (x i) (L i - x i) with h | h
        · exact absurd (hi.trans h) hnear
        · exact hi.trans h
      rw [hfar] at hn1 hn2 hn3
      by_cases hev : Even n
      · simp only [hnear, decide_false, hev, ite_true, Bool.false_eq_true, ite_false]
        simp only [hev, ite_true] at hn3
        refine ⟨?_, ?_, ?_, hcells⟩
        · simp only [event_zero, event_succ, hτdef, hfar, hn3, Real.tanh_neg]
          ring
        · simp only [event_succ]
          linarith
        · simp only [event_succ]
          linarith
      · simp only [hnear, decide_false, hev, Bool.false_eq_true, ite_false]
        simp only [hev, ite_false] at hn3
        refine ⟨?_, ?_, ?_, hcells⟩
        · simp only [event_zero, event_succ, hτdef, hfar, hn3]
          ring
        · simp only [event_succ]
          linarith
        · simp only [event_succ]
          linarith

theorem entropy_room_le_layers (hS : IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) (hΓ : 1 ≤ Γ)
    (hL : ∀ j, 0 < L j) {w : ℝ} (hw : 0 < w) (hwΓ : w < ε * Γ) {N : ℕ} {l : Fin 3}
    (hN : L l < 2 * (N * w)) : S (slice 0 (room L)) ≤ (wallCount L ε * N : ℕ) * S₀ := by
  have h := Real.cosh_arcosh hΓ
  exact entropy_room_le_layers_of_nonneg hS hε hL (Real.arcosh_nonneg hΓ) h.le hw
    (by rwa [h]) hN

theorem entropy_room_le_of_fast_frames (hS : IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) (hΓ : 1 ≤ Γ)
    (hL : ∀ j, 0 < L j) {l : Fin 3} (hl : L l < 2 * (ε * Γ)) :
    S (slice 0 (room L)) ≤ wallCount L ε * S₀ := by
  have hl0 := hL l
  have h := entropy_room_le_layers hS hε hΓ hL (w := (L l / 2 + ε * Γ) / 2) (N := 1) (l := l)
    (by have : 0 < ε * Γ := by positivity
        linarith) (by linarith) (by push_cast; linarith)
  rwa [mul_one] at h

theorem entropy_room_le_all_frames (hS : IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) (hΓ : 1 ≤ Γ)
    (hL : ∀ j, 0 < L j) (l : Fin 3) :
    S (slice 0 (room L)) ≤ (wallCount L ε * (⌊L l / (ε * Γ)⌋₊ + 1) : ℕ) * S₀ := by
  have h0 : 0 < ε * Γ := by positivity
  refine entropy_room_le_layers hS hε hΓ hL (w := ε * Γ / 2) (by positivity) (by linarith)
    (l := l) ?_
  have h1 := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one (L l / (ε * Γ)))
  push_cast
  linarith

end

theorem isCellEntropyUpTo_cellVolume {ε : ℝ} (hε : 0 < ε) (Γ : ℝ) :
    IsCellEntropyUpTo (fun A => cellVolume ε A / ENNReal.ofReal Γ) ε 1 Γ where
  subadditive A B h := by
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right ((isCellEntropy_cellVolume hε).subadditive A B h) _
  bending X τ v hv hτ hX := by
    rw [(isCellEntropy_cellVolume hε).bending X τ v hv hτ hX]
  cell_le i η hη a A hA := by
    have hc := Real.cosh_pos η
    let hi : Fin 3 → ℝ := fun j => a j.succ + if j = i then Real.cosh η * ε else ε
    have hsub : spatial '' ((· + a) '' (boostAlong i η '' A)) ⊆
        {x : Space | ∀ j, x j ∈ Ico (a j.succ) (hi j)} := by
      rintro _ ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, rfl⟩ j
      obtain ⟨h0, h1⟩ := mem_slice_zero.mp (hA he)
      have h2 : 0 ≤ e j.succ ∧ e j.succ < ε := h1 j
      change boostAlong i η e j.succ + a j.succ ∈ Ico (a j.succ) (hi j)
      by_cases hj : j = i
      · subst hj
        simp only [boostAlong_self, h0, mul_zero, zero_add, hi, ite_true, mem_Ico]
        constructor
        · linarith [mul_nonneg hc.le h2.1]
        · linarith [mul_lt_mul_of_pos_left h2.2 hc]
      · simp only [boostAlong_other hj, hi, hj, ite_false, mem_Ico]
        constructor <;> linarith [h2.1, h2.2]
    have hvol : volume {x : Space | ∀ j, x j ∈ Ico (a j.succ) (hi j)} =
        ENNReal.ofReal (ε ^ 3 * Real.cosh η) := by
      rw [volume_box _ _ Ico (fun x y => Real.volume_Ico) fun x y => measurableSet_Ico,
        ← ENNReal.ofReal_prod_of_nonneg fun j _ => ?_]
      · congr 1
        simp only [hi, add_sub_cancel_left, Fin.prod_univ_three]
        fin_cases i <;> simp <;> ring
      · simp only [hi, add_sub_cancel_left]
        split_ifs <;> positivity
    have h3 : volume (spatial '' ((· + a) '' (boostAlong i η '' A))) ≤
        ENNReal.ofReal (ε ^ 3) * ENNReal.ofReal Γ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ((measure_mono hsub).trans hvol.le).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hη (by positivity)))
    refine ENNReal.div_le_of_le_mul (ENNReal.div_le_of_le_mul ?_)
    rwa [one_mul, mul_comm]

theorem cellVolume_room_eq {ε Γ : ℝ} (hε : 0 < ε) (hΓ : 1 ≤ Γ) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) : cellVolume ε (slice 0 (room L)) / ENNReal.ofReal Γ =
      ENNReal.ofReal (L 0 * L 1 * L 2 / (ε ^ 3 * Γ)) := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  rw [cellVolume_room, Fin.prod_univ_three, ← ENNReal.ofReal_mul h0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity), div_div]

assert_no_sorry entropy_room_le_layers
assert_pure_kernel entropy_room_le_of_fast_frames
assert_pure_kernel entropy_room_le_all_frames
assert_pure_kernel isCellEntropyUpTo_cellVolume
assert_pure_kernel cellVolume_room_eq

end PhysProof.Gravity.CellEntropyLimitedFrames
