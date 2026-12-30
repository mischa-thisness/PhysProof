import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PhysProof.Physics.Gravity.CellEntropyBound

/-! Two Test Cases for the Wall Bound — The least number of cells that catch the same observers as a region meets all assumptions and grows like a box's wall. Dropping only the change of moving frame allows growth like the volume. -/

open Set MeasureTheory PhysProof.Gravity.BentSlices PhysProof.Gravity.CellEntropyBound
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.CellEntropyExamples

attribute [local simp] event_zero event_succ boostAlong_zero boostAlong_self

def Meets (A : Set (Fin 4 → ℝ)) (e w : Fin 4 → ℝ) : Prop := ∃ s : ℝ, e + s • w ∈ A

def SameObservers (A B : Set (Fin 4 → ℝ)) : Prop :=
  ∀ e w, lorentzInner w w < 0 → (Meets A e w ↔ Meets B e w)

def KeepsIntervals (g : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∀ a b, lorentzInner (g a - g b) (g a - g b) = lorentzInner (a - b) (a - b)

def CoveredBy (ε : ℝ) (A : Set (Fin 4 → ℝ)) (n : ℕ) : Prop :=
  ∃ B, SameObservers A B ∧ ∃ g : Fin n → (Fin 4 → ℝ) → Fin 4 → ℝ,
    (∀ k, KeepsIntervals (g k)) ∧ B ⊆ ⋃ k, g k '' slice 0 (cell ε)

def cellNumber (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : CoveredBy ε A n), (n : ℝ≥0∞)

theorem cellNumber_le {ε : ℝ} {A : Set (Fin 4 → ℝ)} {n : ℕ} (h : CoveredBy ε A n) :
    cellNumber ε A ≤ n :=
  iInf₂_le n h

theorem cellNumber_congr {ε : ℝ} {A A' : Set (Fin 4 → ℝ)} (h : SameObservers A A') :
    cellNumber ε A = cellNumber ε A' := by
  have h1 : ∀ n, CoveredBy ε A n ↔ CoveredBy ε A' n := fun n =>
    ⟨fun ⟨B, hB, hg⟩ => ⟨B, fun e w hw => (h e w hw).symm.trans (hB e w hw), hg⟩,
      fun ⟨B, hB, hg⟩ => ⟨B, fun e w hw => (h e w hw).trans (hB e w hw), hg⟩⟩
  simp only [cellNumber, h1]

theorem meets_union {A B : Set (Fin 4 → ℝ)} {e w : Fin 4 → ℝ} :
    Meets (A ∪ B) e w ↔ Meets A e w ∨ Meets B e w := by
  simp only [Meets, mem_union, exists_or]

theorem CoveredBy.union {ε : ℝ} {A B : Set (Fin 4 → ℝ)} {m n : ℕ} (hA : CoveredBy ε A m)
    (hB : CoveredBy ε B n) : CoveredBy ε (A ∪ B) (m + n) := by
  obtain ⟨A', hA', g, hg, hgA⟩ := hA
  obtain ⟨B', hB', f, hf, hfB⟩ := hB
  refine ⟨A' ∪ B', fun e w hw => ?_, Fin.append g f, fun k => ?_, ?_⟩
  · rw [meets_union, meets_union, hA' e w hw, hB' e w hw]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa using hg i
    · simpa using hf i
  · rintro e (he | he)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hgA he)
      exact mem_iUnion.mpr ⟨Fin.castAdd n k, by simpa using hk⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hfB he)
      exact mem_iUnion.mpr ⟨Fin.natAdd m k, by simpa using hk⟩

theorem cellNumber_union_le (ε : ℝ) (A B : Set (Fin 4 → ℝ)) :
    cellNumber ε (A ∪ B) ≤ cellNumber ε A + cellNumber ε B := by
  simp only [cellNumber, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun m hm => le_iInf₂ fun n hn => ?_
  exact (cellNumber_le (hn.union hm)).trans (by push_cast; rfl)

theorem CoveredBy.image {ε : ℝ} {A : Set (Fin 4 → ℝ)} {n : ℕ} (h : CoveredBy ε A n)
    {g : (Fin 4 → ℝ) → Fin 4 → ℝ} (hg : KeepsIntervals g)
    (hobs : ∀ A B, SameObservers A B → SameObservers (g '' A) (g '' B)) :
    CoveredBy ε (g '' A) n := by
  obtain ⟨B, hB, f, hf, hfB⟩ := h
  refine ⟨g '' B, hobs A B hB, fun k => g ∘ f k, fun k a b => ?_, ?_⟩
  · exact (hg _ _).trans (hf k a b)
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨k, c, hc, rfl⟩ := mem_iUnion.mp (hfB he)
    exact mem_iUnion.mpr ⟨k, c, hc, rfl⟩

theorem cellNumber_image {ε : ℝ} (A : Set (Fin 4 → ℝ)) {g g' : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hg : KeepsIntervals g) (hg' : KeepsIntervals g') (hinv : ∀ e, g' (g e) = e)
    (hobs : ∀ A B, SameObservers A B → SameObservers (g '' A) (g '' B))
    (hobs' : ∀ A B, SameObservers A B → SameObservers (g' '' A) (g' '' B)) :
    cellNumber ε (g '' A) = cellNumber ε A := by
  refine le_antisymm (le_iInf₂ fun n hn => cellNumber_le (hn.image hg hobs))
    (le_iInf₂ fun n hn => ?_)
  have h := hn.image hg' hobs'
  rw [image_image] at h
  simp only [hinv, image_id'] at h
  exact cellNumber_le h

theorem cellNumber_shift (ε : ℝ) (a : Fin 4 → ℝ) (A : Set (Fin 4 → ℝ)) :
    cellNumber ε ((· + a) '' A) = cellNumber ε A := by
  have hk : ∀ a : Fin 4 → ℝ, KeepsIntervals (· + a) := fun a x y => by
    simp only [add_sub_add_right_eq_sub]
  have hm : ∀ (a : Fin 4 → ℝ) (A : Set (Fin 4 → ℝ)) e w,
      Meets ((· + a) '' A) e w ↔ Meets A (e - a) w := fun a A e w => by
    refine exists_congr fun s => ⟨?_, fun h => ⟨_, h, by simp only []; abel⟩⟩
    rintro ⟨x, hx, h⟩
    rwa [show e - a + s • w = x by rw [eq_sub_of_add_eq h]; abel]
  have ho : ∀ (a : Fin 4 → ℝ) (A B : Set (Fin 4 → ℝ)), SameObservers A B →
      SameObservers ((· + a) '' A) ((· + a) '' B) := fun a A B h e w hw => by
    rw [hm, hm]
    exact h _ w hw
  exact cellNumber_image A (hk a) (hk (-a)) (fun e => by simp) (ho a) (ho (-a))

theorem cellNumber_lorentz (ε : ℝ) (Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hΛ : ∀ x, lorentzInner (Λ x) (Λ x) = lorentzInner x x) (A : Set (Fin 4 → ℝ)) :
    cellNumber ε (Λ '' A) = cellNumber ε A := by
  have hΛ' : ∀ x, lorentzInner (Λ.symm x) (Λ.symm x) = lorentzInner x x := fun x => by
    rw [← hΛ (Λ.symm x), Λ.apply_symm_apply]
  have hm : ∀ (Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) (A : Set (Fin 4 → ℝ)) e w,
      Meets (Λ '' A) e w ↔ Meets A (Λ.symm e) (Λ.symm w) := fun Λ A e w => by
    refine exists_congr fun s => ?_
    rw [← map_smul, ← map_add]
    exact ⟨fun ⟨x, hx, h⟩ => by rwa [← h, Λ.symm_apply_apply],
      fun h => ⟨_, h, Λ.apply_symm_apply _⟩⟩
  have ho : ∀ (Λ : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)),
      (∀ x, lorentzInner (Λ.symm x) (Λ.symm x) = lorentzInner x x) →
      ∀ A B : Set (Fin 4 → ℝ), SameObservers A B → SameObservers (Λ '' A) (Λ '' B) :=
    fun Λ h A B hAB e w hw => by
      rw [hm, hm]
      exact hAB _ _ (by rwa [h])
  exact cellNumber_image A (fun a b => by rw [← map_sub, hΛ])
    (g' := Λ.symm) (fun a b => by rw [← map_sub, hΛ']) Λ.symm_apply_apply (ho Λ hΛ')
    (ho Λ.symm (by simpa using hΛ))

theorem boostAlong_neg_self (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) :
    boostAlong i (-η) (boostAlong i η e) = e := by
  have h := Real.cosh_sq_sub_sinh_sq η
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [boostAlong_zero, boostAlong_self, Real.cosh_neg, Real.sinh_neg]
    linear_combination e 0 * h
  · by_cases hj : j = i
    · subst hj
      simp only [boostAlong_zero, boostAlong_self, Real.cosh_neg, Real.sinh_neg]
      linear_combination e j.succ * h
    · rw [boostAlong_other hj, boostAlong_other hj]

def boostEquiv (i : Fin 3) (η : ℝ) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := boostAlong i η
  invFun := boostAlong i (-η)
  left_inv := boostAlong_neg_self i η
  right_inv e := by simpa using boostAlong_neg_self i (-η) e
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [boostAlong_zero, Pi.add_apply]
      ring
    · by_cases hj : j = i
      · subst hj
        simp only [boostAlong_self, Pi.add_apply]
        ring
      · simp only [boostAlong_other hj, Pi.add_apply]
  map_smul' c x := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [boostAlong_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · by_cases hj : j = i
      · subst hj
        simp only [boostAlong_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      · simp only [boostAlong_other hj, Pi.smul_apply, RingHom.id_apply]

theorem lorentzInner_boostAlong (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) :
    lorentzInner (boostAlong i η e) (boostAlong i η e) = lorentzInner e e := by
  have h := Real.cosh_sq_sub_sinh_sq η
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  rw [lorentzInner_apply, lorentzInner_apply, h1, h2, h3]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, boostAlong_zero, boostAlong_self,
      boostAlong_other (show (0 : Fin 3) ≠ 1 by decide),
      boostAlong_other (show (0 : Fin 3) ≠ 2 by decide),
      boostAlong_other (show (1 : Fin 3) ≠ 0 by decide),
      boostAlong_other (show (1 : Fin 3) ≠ 2 by decide),
      boostAlong_other (show (2 : Fin 3) ≠ 0 by decide),
      boostAlong_other (show (2 : Fin 3) ≠ 1 by decide)]
  · linear_combination (e (0 : Fin 3).succ ^ 2 - e 0 ^ 2) * h
  · linear_combination (e (1 : Fin 3).succ ^ 2 - e 0 ^ 2) * h
  · linear_combination (e (2 : Fin 3).succ ^ 2 - e 0 ^ 2) * h

theorem boostInvariant_cellNumber (ε : ℝ) : BoostInvariant (cellNumber ε) := fun i η A =>
  cellNumber_lorentz ε (boostEquiv i η) (lorentzInner_boostAlong i η) A

def velocity (w : Fin 4 → ℝ) : Space := WithLp.toLp 2 fun j => w j.succ / w 0

def position (e w : Fin 4 → ℝ) : Space := WithLp.toLp 2 fun j => e j.succ - e 0 * (w j.succ / w 0)

theorem time_ne_zero {w : Fin 4 → ℝ} (hw : lorentzInner w w < 0) : w 0 ≠ 0 := fun h => by
  rw [lorentzInner_apply, h] at hw
  nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_nonneg (w 3)]

theorem norm_velocity_lt_one {w : Fin 4 → ℝ} (hw : lorentzInner w w < 0) : ‖velocity w‖ < 1 := by
  have h0 := time_ne_zero hw
  rw [lorentzInner_apply] at hw
  rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [velocity, Real.norm_eq_abs, sq_abs, div_pow]
  rw [← add_div, ← add_div, div_lt_one (by positivity)]
  change w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 < w 0 ^ 2
  linarith

theorem add_smul_eq_event {e w : Fin 4 → ℝ} (hw : w 0 ≠ 0) (s : ℝ) :
    e + s • w = event (e 0 + s * w 0) (position e w + (e 0 + s * w 0) • velocity w) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp only [event_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, position, velocity,
      PiLp.add_apply, PiLp.smul_apply]
    field_simp
    ring

theorem meets_slice_iff {τ : Space → ℝ} {X : Set Space} {e w : Fin 4 → ℝ} (hw : w 0 ≠ 0) :
    Meets (slice τ X) e w ↔
      ∃ t, position e w + t • velocity w ∈ X ∧ τ (position e w + t • velocity w) = t := by
  constructor
  · rintro ⟨s, x, hx, hs⟩
    rw [add_smul_eq_event hw] at hs
    have h0 : τ x = e 0 + s * w 0 := by simpa using congrFun hs 0
    have h1 : x = position e w + (e 0 + s * w 0) • velocity w := by
      ext j
      simpa using congrFun hs j.succ
    exact ⟨e 0 + s * w 0, h1 ▸ hx, h1 ▸ h0⟩
  · rintro ⟨t, ht, hτ⟩
    refine ⟨(t - e 0) / w 0, _, ht, ?_⟩
    have h : e 0 + (t - e 0) / w 0 * w 0 = t := by field_simp; ring
    rw [add_smul_eq_event hw, h]
    simp only [hτ]

theorem sameObservers_bend {X : Set Space} {τ : Space → ℝ} {v : ℝ} (hv : v < 1)
    (hτ : SlowerThanLight v τ) (hedge : ∀ z ∈ frontier X, τ z = 0) :
    SameObservers (slice τ X) (slice 0 X) := by
  intro e w hw
  have h0 := time_ne_zero hw
  have hu := norm_velocity_lt_one hw
  rw [meets_slice_iff h0, meets_slice_iff h0]
  constructor
  · rintro ⟨t, ht, hs⟩
    exact ⟨0, by simpa using crosses_flat_of_crosses_bent hv hτ hedge hu ht hs, rfl⟩
  · rintro ⟨t, ht, hs⟩
    obtain rfl : t = 0 := by simpa using hs.symm
    exact crosses_bent_of_crosses_flat hv hτ hedge hu (by simpa using ht)

theorem isCellEntropy_cellNumber (ε : ℝ) : IsCellEntropy (cellNumber ε) ε 1 where
  subadditive A B _ := cellNumber_union_le ε A B
  bending X τ v hv hτ hedge := cellNumber_congr (sameObservers_bend hv hτ hedge)
  shift := cellNumber_shift ε
  cell_le A hA := by
    have h : CoveredBy ε A 1 := ⟨A, fun _ _ _ => Iff.rfl, fun _ => id, fun _ _ _ => rfl,
      fun a ha => mem_iUnion.mpr ⟨0, a, hA ha, rfl⟩⟩
    simpa using cellNumber_le h

theorem event_origin : event 0 0 = 0 := funext fun j => Fin.cases rfl (fun _ => rfl) j

theorem time_le_of_sameObservers {L : Fin 3 → ℝ} {B : Set (Fin 4 → ℝ)}
    (hB : SameObservers (slice 0 (room L)) B) {t : ℝ} {p : Space} (h : event t p ∈ B)
    (i : Fin 3) (hi : 0 < p i) : |t| ≤ p i := by
  by_contra hlt
  push Not at hlt
  have ht : t ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hlt
    exact lt_asymm hlt hi
  set u : Space := EuclideanSpace.single i (p i / t) with hu
  have hun : ‖u‖ < 1 := by
    rw [hu, PiLp.norm_single, Real.norm_eq_abs, abs_div, abs_of_pos hi]
    exact (div_lt_one (hi.trans hlt)).mpr hlt
  have hw : lorentzInner (event 1 u) (event 1 u) < 0 := by
    have h1 := lorentzInner_event_sub 1 0 u 0
    rw [event_origin, sub_zero, sub_zero, sub_zero] at h1
    rw [h1]
    have := norm_nonneg u
    nlinarith
  obtain ⟨t', hx, ht'⟩ := (meets_slice_iff (time_ne_zero hw)).mp
    ((hB (event t p) (event 1 u) hw).mpr ⟨0, by simpa using h⟩)
  have h0 := (hx i).1
  rw [← ht'] at h0
  simp only [position, hu, event_zero, event_succ, Pi.zero_apply, zero_smul, add_zero,
    PiLp.single_eq_same, div_one] at h0
  rw [mul_div_cancel₀ _ ht, sub_self] at h0
  exact lt_irrefl _ h0

theorem lorentzInner_sub_lt_of_cell {ε : ℝ} {a b : Fin 4 → ℝ} (ha : a ∈ slice 0 (cell ε))
    (hb : b ∈ slice 0 (cell ε)) : lorentzInner (a - b) (a - b) < 3 * ε ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have h : ∀ j, (x j - y j) ^ 2 < ε ^ 2 := fun j => by
    have h1 := hx j
    have h2 := hy j
    rw [sq_lt_sq, abs_of_pos (h1.1.trans_lt h1.2), abs_lt]
    constructor <;> linarith
  rw [lorentzInner_event_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_self]
  linarith [h 0, h 1, h 2]

theorem wall_grid_le_cellNumber {ε : ℝ} (hε : 0 < ε) {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j)
    (i : Fin 3) : ((∏ j, if j = i then 1 else ⌊L j / (2 * ε)⌋₊ : ℕ) : ℝ≥0∞) ≤
      cellNumber ε (slice 0 (room L)) := by
  refine le_iInf₂ fun n ⟨B, hB, g, hg, hcov⟩ => ?_
  let G : Finset (Fin 3 → ℕ) :=
    Fintype.piFinset fun j => if j = i then {0} else Finset.range ⌊L j / (2 * ε)⌋₊
  have hG : G.card = ∏ j, if j = i then 1 else ⌊L j / (2 * ε)⌋₊ := by
    simp only [G, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [← hG, Nat.cast_le]
  set δ := min (ε / 2) (L i / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [hL i])
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδL : δ ≤ L i / 2 := min_le_right _ _
  let p : (Fin 3 → ℕ) → Space := fun k =>
    WithLp.toLp 2 fun j => if j = i then δ else (2 * k j + 1) * ε
  have hpi : ∀ k, p k i = δ := fun k => by simp [p]
  have hpj : ∀ k, ∀ j ≠ i, p k j = (2 * k j + 1) * ε := fun k j hj => by simp [p, hj]
  have hroom : ∀ k ∈ G, p k ∈ room L := fun k hk j => by
    by_cases hj : j = i
    · subst hj
      rw [hpi]
      exact ⟨hδ0, by linarith [hL j]⟩
    · rw [hpj k j hj]
      have h1 : k j < ⌊L j / (2 * ε)⌋₊ := by
        simpa [hj] using Fintype.mem_piFinset.mp hk j
      have h2 : ((k j + 1 : ℕ) : ℝ) ≤ L j / (2 * ε) :=
        (Nat.le_floor_iff (div_nonneg (hL j).le (by linarith))).mp h1
      rw [le_div_iff₀ (by linarith)] at h2
      push_cast at h2
      exact ⟨by positivity, by linarith⟩
  have hmeet : ∀ k ∈ G, ∃ t : ℝ, |t| ≤ δ ∧ ∃ c, event t (p k) ∈ g c '' slice 0 (cell ε) := by
    intro k hk
    have hw : lorentzInner (event 1 0) (event 1 0) < 0 := by
      have h1 := lorentzInner_event_sub 1 0 0 0
      rw [event_origin, sub_zero] at h1
      rw [h1]
      norm_num
    obtain ⟨s, hs⟩ := (hB (event 0 (p k)) (event 1 0) hw).mp ⟨0, p k, hroom k hk, by simp⟩
    have h1 : event 0 (p k) + s • event 1 0 = event s (p k) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [h1] at hs
    refine ⟨s, ?_, mem_iUnion.mp (hcov hs)⟩
    have := time_le_of_sameObservers hB hs i (by rw [hpi]; exact hδ0)
    rwa [hpi] at this
  choose t ht c hc using hmeet
  have hinj : Function.Injective fun k : G => c k.1 k.2 := by
    rintro ⟨k, hk⟩ ⟨k', hk'⟩ hcc
    by_contra hne
    rw [Subtype.mk.injEq] at hne
    simp only [] at hcc
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hji : j ≠ i := fun h => hj (by
      have h1 := Fintype.mem_piFinset.mp hk j
      have h2 := Fintype.mem_piFinset.mp hk' j
      simp only [h, ite_true, Finset.mem_singleton] at h1 h2
      rw [h, h1, h2])
    obtain ⟨a, ha, hga⟩ := hc k hk
    obtain ⟨b, hb, hgb⟩ := hc k' hk'
    rw [← hcc] at hgb
    have h1 := lorentzInner_sub_lt_of_cell ha hb
    rw [← hg (c k hk) a b, hga, hgb, lorentzInner_event_sub] at h1
    have h2 : (p k j - p k' j) ^ 2 ≤ ‖p k - p k'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa using Finset.single_le_sum (f := fun j => ‖(p k - p k') j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (1 : ℝ) ≤ ((k j : ℝ) - k' j) ^ 2 := by
      have h4 : (1 : ℤ) ≤ ((k j : ℤ) - k' j) ^ 2 := by
        have : ((k j : ℤ) - k' j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
        have h := Int.one_le_abs this
        rw [← sq_abs]
        nlinarith
      exact_mod_cast h4
    have h5 : (p k j - p k' j) ^ 2 = 4 * ε ^ 2 * ((k j : ℝ) - k' j) ^ 2 := by
      rw [hpj k j hji, hpj k' j hji]
      ring
    have h6 : (t k hk - t k' hk') ^ 2 ≤ ε ^ 2 := by
      have h7 := abs_le.mp (ht k hk)
      have h8 := abs_le.mp (ht k' hk')
      rw [sq_le_sq, abs_of_pos hε, abs_le]
      constructor <;> linarith
    nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * ε ^ 2 by positivity)]
  simpa using Fintype.card_le_of_injective _ hinj

def spatial (e : Fin 4 → ℝ) : Space := WithLp.toLp 2 fun j => e j.succ

def cellVolume (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  volume (spatial '' A) / ENNReal.ofReal (ε ^ 3)

theorem spatial_slice (τ : Space → ℝ) (X : Set Space) : spatial '' slice τ X = X := by
  rw [slice, image_image]
  exact image_id X

theorem volume_box (a b : Fin 3 → ℝ) (I : ℝ → ℝ → Set ℝ)
    (hI : ∀ x y, volume (I x y) = ENNReal.ofReal (y - x)) (hm : ∀ x y, MeasurableSet (I x y)) :
    volume {x : Space | ∀ j, x j ∈ I (a j) (b j)} = ∏ j, ENNReal.ofReal (b j - a j) := by
  have h : {x : Space | ∀ j, x j ∈ I (a j) (b j)} =
      WithLp.ofLp ⁻¹' univ.pi fun j => I (a j) (b j) := by
    ext x
    simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun j => hm _ _).nullMeasurableSet, volume_pi_pi]
  simp only [hI]

theorem isCellEntropy_cellVolume {ε : ℝ} (hε : 0 < ε) : IsCellEntropy (cellVolume ε) ε 1 where
  subadditive A B _ := by
    rw [cellVolume, cellVolume, cellVolume, image_union, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right (measure_union_le _ _) _
  bending X τ v _ _ _ := by rw [cellVolume, cellVolume, spatial_slice, spatial_slice]
  shift a A := by
    have h : spatial '' ((· + a) '' A) = (· + spatial a) '' (spatial '' A) := by
      rw [image_image, image_image]
      rfl
    rw [cellVolume, cellVolume, h, image_add_right, measure_preimage_add_right]
  cell_le A hA := by
    have h1 : volume (cell ε) = ENNReal.ofReal (ε ^ 3) := by
      have h := volume_box (fun _ => 0) (fun _ => ε) Ico (fun x y => Real.volume_Ico)
        fun x y => measurableSet_Ico
      simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      rw [ENNReal.ofReal_pow hε.le, ← h]
      rfl
    have h2 : volume (spatial '' A) ≤ ENNReal.ofReal (ε ^ 3) := by
      rw [← h1]
      exact measure_mono ((image_mono hA).trans (spatial_slice 0 _).le)
    exact ENNReal.div_le_of_le_mul (by rwa [one_mul])

theorem cellVolume_rotate (ε : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (A : Set (Fin 4 → ℝ)) :
    cellVolume ε ((fun e => event (e 0) (R (spatial e))) '' A) = cellVolume ε A := by
  have h : spatial '' ((fun e => event (e 0) (R (spatial e))) '' A) = R '' (spatial '' A) := by
    rw [image_image, image_image]
    rfl
  rw [cellVolume, cellVolume, h, R.image_eq_preimage_symm]
  congr 1
  exact R.symm.measurePreserving.measure_preimage_equiv (f := R.symm.toMeasurableEquiv) _

theorem cellVolume_room (ε : ℝ) (L : Fin 3 → ℝ) :
    cellVolume ε (slice 0 (room L)) = (∏ j, ENNReal.ofReal (L j)) / ENNReal.ofReal (ε ^ 3) := by
  have h := volume_box (fun _ => 0) L Ioo (fun x y => Real.volume_Ioo) fun x y => measurableSet_Ioo
  simp only [sub_zero] at h
  rw [cellVolume, spatial_slice, ← h]
  rfl

theorem not_boostInvariant_cellVolume : ¬ BoostInvariant (cellVolume 1) := fun h => by
  have h1 := entropy_room_le (isCellEntropy_cellVolume one_pos) h one_pos (L := fun _ => 7)
    fun _ => by norm_num
  rw [cellVolume_room, wallCount] at h1
  norm_num [← ENNReal.ofReal_pow] at h1

assert_no_sorry wall_grid_le_cellNumber
assert_pure_kernel isCellEntropy_cellNumber
assert_pure_kernel cellNumber_lorentz
assert_pure_kernel wall_grid_le_cellNumber
assert_pure_kernel isCellEntropy_cellVolume
assert_pure_kernel cellVolume_room

end PhysProof.Gravity.CellEntropyExamples
