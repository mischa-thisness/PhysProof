import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Denumerable
import PhysProof.Targets.SpectralGap.LoaderProgram
import PhysProof.Targets.SpectralGap.MagnonBand

/-! Gadget Encoding — Program `n`'s interaction table is primitive recursive in `n`. -/

namespace PhysProof.SpectralGap

open PhysProof.CounterUniversality

section Flag

variable {T : Type*}

def flagged (R : TileRel T) : TileRel (T × Bool) where
  H a b := (a.2 = false ∧ b.2 = false) ∧ R.H a.1 b.1
  V a b := (a.2 = false ∧ b.2 = false) ∧ R.V a.1 b.1

theorem flagged_vacuumFree (R : TileRel T) (t : T) : VacuumFree (flagged R) (t, true) where
  hl _ h := Bool.noConfusion h.1.1
  hr _ h := Bool.noConfusion h.1.2
  vl _ h := Bool.noConfusion h.1.1
  vr _ h := Bool.noConfusion h.1.2

theorem flagged_tilesTorus_iff (R : TileRel T) (L : ℕ) :
    (flagged R).TilesTorus L ↔ R.TilesTorus L := by
  constructor
  · rintro ⟨t, hH, hV⟩
    exact ⟨fun x y => (t x y).1, fun x y => (hH x y).2, fun x y => (hV x y).2⟩
  · rintro ⟨t, hH, hV⟩
    exact ⟨fun x y => (t x y, false), fun x y => ⟨⟨rfl, rfl⟩, hH x y⟩,
      fun x y => ⟨⟨rfl, rfl⟩, hV x y⟩⟩

end Flag

section Congruence

variable {A A' : Type*} {R : TileRel A} {R' : TileRel A'}

theorem bondKind_congr {a b : SiteLabel A} {a' b' : SiteLabel A'}
    (h₁ : b.2 = b'.2) (h₂ : a.2 = a'.2) (hH : R.H a.1 b.1 ↔ R'.H a'.1 b'.1)
    (hV : R.V a.1 b.1 ↔ R'.V a'.1 b'.1) : bondKind R a b = bondKind R' a' b' := by
  unfold bondKind
  by_cases h1 : b'.2 = a'.2 ∧ R'.H a'.1 b'.1
  · rw [ite_eq_left h1, ite_eq_left ⟨by rw [h₁, h₂, h1.1], hH.mpr h1.2⟩]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨by rw [← h₁, ← h₂, h.1], hH.mp h.2⟩]
    by_cases h2 : b'.2 = a'.2 + 1 ∧ R'.V a'.1 b'.1
    · rw [ite_eq_left h2, ite_eq_left ⟨by rw [h₁, h₂, h2.1], hV.mpr h2.2⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 ⟨by rw [← h₁, ← h₂, h.1], hV.mp h.2⟩]

theorem bellEntry_congr {a₀ : A} {a₀' : A'} {p q : Cell A × Cell A} {p' q' : Cell A' × Cell A'}
    (hk : bondKind R p.1.1 p.2.1 = bondKind R' p'.1.1 p'.2.1)
    (hb₁ : p.1.2 = p'.1.2) (hb₂ : p.2.2 = p'.2.2) (hc₁ : q.1.2 = q'.1.2) (hc₂ : q.2.2 = q'.2.2)
    (hl₁ : p.1.1 = q.1.1 ↔ p'.1.1 = q'.1.1) (hl₂ : p.2.1 = q.2.1 ↔ p'.2.1 = q'.2.1)
    (hv₁ : p.1 = vacuumCell a₀ ↔ p'.1 = vacuumCell a₀')
    (hv₂ : p.2 = vacuumCell a₀ ↔ p'.2 = vacuumCell a₀') :
    pairEntry (fun c => cellPenalty R a₀ c.1 c.2) (cellFlip R) p q =
      pairEntry (fun c => cellPenalty R' a₀' c.1 c.2) (cellFlip R') p' q' := by
  classical
  obtain ⟨⟨l₁, b₁⟩, l₂, b₂⟩ := p
  obtain ⟨⟨l₃, b₃⟩, l₄, b₄⟩ := q
  obtain ⟨⟨l₁', b₁'⟩, l₂', b₂'⟩ := p'
  obtain ⟨⟨l₃', b₃'⟩, l₄', b₄'⟩ := q'
  simp only at hk hb₁ hb₂ hc₁ hc₂ hl₁ hl₂ hv₁ hv₂
  subst hb₁ hb₂ hc₁ hc₂
  have hsame : (((l₁, b₁), (l₂, b₂)) : Cell A × Cell A) = ((l₃, b₃), (l₄, b₄)) ↔
      (((l₁', b₁), (l₂', b₂)) : Cell A' × Cell A') = ((l₃', b₃), (l₄', b₄)) := by
    simp only [Prod.mk.injEq, hl₁, hl₂]
  have hflip : cellFlip R ((l₁, b₁), (l₂, b₂)) = ((l₃, b₃), (l₄, b₄)) ↔
      cellFlip R' ((l₁', b₁), (l₂', b₂)) = ((l₃', b₃), (l₄', b₄)) := by
    simp only [cellFlip, hk]
    cases bondKind R' l₁' l₂' with
    | none => exact hsame
    | some c => simp only [flipBit, Prod.mk.injEq, hl₁, hl₂]
  have hpen : cellPenalty R a₀ (l₁, b₁) (l₂, b₂) = cellPenalty R' a₀' (l₁', b₁) (l₂', b₂) := by
    simp only [cellPenalty, hk]
    cases bondKind R' l₁' l₂' with
    | none => exact if_congr (and_congr hv₁ hv₂) rfl rfl
    | some c => rfl
  exact pairEntry_congr hpen hsame hflip

end Congruence

section Machine

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]

abbrev Cargo (Q J : Type) :=
  (Option Q × Bool × Bool × (Option J → Track)) × Bool × Bool × ZMod 3 × (Bool × Bool → Bool)

abbrev MachineTile (Q J : Type) (n : ℕ) := Tile (LoaderPoint Q n) J × Bool

def packCell (n : ℕ) : Fin (n + 1) × Cargo Q J ≃ Cell (MachineTile Q J n × Bool) where
  toFun p := (((((((p.1, p.2.1.1), p.2.1.2.1, p.2.1.2.2.1), p.2.1.2.2.2), p.2.2.1), p.2.2.2.1),
    p.2.2.2.2.1), p.2.2.2.2.2)
  invFun c := (c.1.1.1.1.1.1.1, (c.1.1.1.1.1.1.2, c.1.1.1.1.1.2.1, c.1.1.1.1.1.2.2,
    c.1.1.1.1.2), c.1.1.1.2, c.1.1.2, c.1.2, c.2)
  left_inv _ := rfl
  right_inv _ := rfl

def machineRel (M : Counter.Machine Q J) (r : J) (n : ℕ) : TileRel (MachineTile Q J n) :=
  flagged (counterTiles (loader M r n) (loaderStart Q n))

def vacuumTile (Q J : Type) (n : ℕ) : MachineTile Q J n :=
  ((((0, none), false, false), fun _ => (0, 0, 0)), true)

omit [Fintype Q] [Fintype J] in
theorem factor_loader (M : Counter.Machine Q J) (r : J) {n m : ℕ} (i : Fin (n + 1))
    (i' : Fin (m + 1)) (q : Option Q) (b : Bool × Bool) :
    factor (loader M r n) ((i, q), b) = factor (loader M r m) ((i', q), b) := by
  funext k
  cases k with
  | none => rfl
  | some j =>
    cases q with
    | none => rfl
    | some q =>
      simp only [factor, loader]
      cases M.instr q <;> rfl

omit [Fintype Q] [Fintype J] in
theorem machineRel_H_congr (M : Counter.Machine Q J) (r : J) {n m : ℕ} {i₁ i₂ : Fin (n + 1)}
    {k₁ k₂ : Fin (m + 1)} (x₁ x₂ : Cargo Q J) (h : i₁.val = i₂.val ↔ k₁.val = k₂.val) :
    (machineRel M r n).H (packCell n (i₁, x₁)).1.1.1 (packCell n (i₂, x₂)).1.1.1 ↔
      (machineRel M r m).H (packCell m (k₁, x₁)).1.1.1 (packCell m (k₂, x₂)).1.1.1 := by
  simp only [machineRel, flagged, counterTiles, packCell, Equiv.coe_fn_mk, Prod.mk.injEq,
    Fin.ext_iff, h, factor_loader M r i₁ k₁]

omit [Fintype Q] [Fintype J] in
theorem machineRel_V_congr (M : Counter.Machine Q J) (r : J) {n m : ℕ} {i₁ i₂ : Fin (n + 1)}
    {k₁ k₂ : Fin (m + 1)} (x₁ x₂ : Cargo Q J) (hs : i₁.val = i₂.val + 1 ↔ k₁.val = k₂.val + 1)
    (h₁ : i₁.val = 0 ↔ k₁.val = 0) (h₂ : i₂.val = 0 ↔ k₂.val = 0)
    (hl : i₂.val = n ↔ k₂.val = m) :
    (machineRel M r n).V (packCell n (i₁, x₁)).1.1.1 (packCell n (i₂, x₂)).1.1.1 ↔
      (machineRel M r m).V (packCell m (k₁, x₁)).1.1.1 (packCell m (k₂, x₂)).1.1.1 := by
  obtain ⟨⟨q₁, b₁, c₁, t₁⟩, f₁, m₁, z₁, s₁⟩ := x₁
  obtain ⟨⟨q₂, b₂, c₂, t₂⟩, f₂, m₂, z₂, s₂⟩ := x₂
  simp only [machineRel, flagged, counterTiles, packCell, Equiv.coe_fn_mk]
  refine and_congr_right fun _ => ?_
  cases q₁ with
  | none =>
    simp only [loader]
    refine and_congr_left fun _ => ?_
    by_cases h0 : k₁.val = 0
    · have h0' := h₁.mpr h0
      simp only [h0, h0', ite_true, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, h₂]
    · have h0' := mt h₁.mp h0
      simp only [h0, h0', ite_false, Prod.mk.injEq, Fin.ext_iff]
      refine and_congr_left fun _ => ?_
      constructor
      · intro h
        have := hs.mp (by omega)
        omega
      · intro h
        have := hs.mpr (by omega)
        omega
  | some q =>
    simp only [loader]
    cases M.instr q with
    | halt =>
      simp only [loaderStart, Prod.mk.injEq, Fin.ext_iff, Fin.val_last, hl]
    | inc j p =>
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, h₂]
    | test j z d =>
      cases b₁ <;> simp only [Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_zero, h₂]

omit [Fintype Q] [Fintype J] in
theorem machineEntry_congr (M : Counter.Machine Q J) (r : J) {n m : ℕ}
    {i₁ i₂ i₃ i₄ : Fin (n + 1)} {k₁ k₂ k₃ k₄ : Fin (m + 1)} (x₁ x₂ x₃ x₄ : Cargo Q J)
    (h : i₁.val = i₂.val ↔ k₁.val = k₂.val) (hs : i₁.val = i₂.val + 1 ↔ k₁.val = k₂.val + 1)
    (h₁ : i₁.val = 0 ↔ k₁.val = 0) (h₂ : i₂.val = 0 ↔ k₂.val = 0)
    (hl : i₂.val = n ↔ k₂.val = m) (h₃ : i₁.val = i₃.val ↔ k₁.val = k₃.val)
    (h₄ : i₂.val = i₄.val ↔ k₂.val = k₄.val) :
    gadgetEntry (machineRel M r n) (vacuumTile Q J n) (packCell n (i₁, x₁), packCell n (i₂, x₂))
        (packCell n (i₃, x₃), packCell n (i₄, x₄)) =
      gadgetEntry (machineRel M r m) (vacuumTile Q J m)
        (packCell m (k₁, x₁), packCell m (k₂, x₂)) (packCell m (k₃, x₃), packCell m (k₄, x₄)) := by
  have hsame : ∀ y₁ y₂ : Cargo Q J, (packCell n (i₁, y₁), packCell n (i₂, y₂)) =
      (packCell n (i₃, x₃), packCell n (i₄, x₄)) ↔ (packCell m (k₁, y₁), packCell m (k₂, y₂)) =
      (packCell m (k₃, x₃), packCell m (k₄, x₄)) := fun y₁ y₂ => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, h₃, h₄]
  refine congrArg₂ (· + ·) (bellEntry_congr (bondKind_congr rfl rfl (machineRel_H_congr M r x₁ x₂ h)
    (machineRel_V_congr M r x₁ x₂ hs h₁ h₂ hl)) rfl rfl rfl rfl ?_ ?_ ?_ ?_) ?_
  · simp only [packCell, Equiv.coe_fn_mk, Prod.mk.injEq, Fin.ext_iff, h₃]
  · simp only [packCell, Equiv.coe_fn_mk, Prod.mk.injEq, Fin.ext_iff, h₄]
  · simp only [packCell, Equiv.coe_fn_mk, vacuumCell, vacuumTile, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_zero, h₁]
  · simp only [packCell, Equiv.coe_fn_mk, vacuumCell, vacuumTile, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_zero, h₂]
  · exact pairEntry_congr rfl (hsame x₁ x₂)
      (hsame (x₁.1, x₁.2.1, x₂.2.2.1, x₁.2.2.2) (x₂.1, x₂.2.1, x₁.2.2.1, x₂.2.2.2))

abbrev cargoCard (Q J : Type) [Fintype Q] [Fintype J] [DecidableEq J] : ℕ :=
  Fintype.card (Cargo Q J)

local instance : NeZero (cargoCard Q J) := ⟨Fintype.card_ne_zero⟩

abbrev gadgetDim (Q J : Type) [Fintype Q] [Fintype J] [DecidableEq J] (n : ℕ) : ℕ :=
  (n + 1) * cargoCard Q J

theorem two_le_gadgetDim (n : ℕ) : 2 ≤ gadgetDim Q J n := by
  have h : 1 < cargoCard Q J := Fintype.one_lt_card
  calc 2 ≤ 1 * cargoCard Q J := by omega
    _ ≤ (n + 1) * cargoCard Q J := Nat.mul_le_mul_right _ (by omega)

noncomputable def cellIndex (n : ℕ) : Cell (MachineTile Q J n × Bool) ≃ Fin (gadgetDim Q J n) :=
  (packCell n).symm.trans
    (((Equiv.refl _).prodCongr (Fintype.equivFin (Cargo Q J))).trans finProdFinEquiv)

noncomputable def cargoAt (m : ℕ) : Cargo Q J :=
  (Fintype.equivFin (Cargo Q J)).symm (Fin.ofNat (cargoCard Q J) m)

noncomputable def cellAt (n m : ℕ) : Cell (MachineTile Q J n × Bool) :=
  packCell n (Fin.ofNat (n + 1) (m / cargoCard Q J), cargoAt m)

noncomputable def pairAt (n m : ℕ) :
    Cell (MachineTile Q J n × Bool) × Cell (MachineTile Q J n × Bool) :=
  (cellAt n (m / gadgetDim Q J n), cellAt n (m % gadgetDim Q J n))

theorem cellAt_cellIndex (n : ℕ) (c : Cell (MachineTile Q J n × Bool)) :
    cellAt n (cellIndex n c).val = c := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (packCell n).surjective c
  have hval : (cellIndex n (packCell n (i, x))).val =
      (Fintype.equivFin (Cargo Q J) x).val + cargoCard Q J * i.val := by
    simp only [cellIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hlt := (Fintype.equivFin (Cargo Q J) x).isLt
  have hpos : 0 < cargoCard Q J := Fintype.card_pos
  have h1 : Fin.ofNat (n + 1) (((Fintype.equivFin (Cargo Q J) x).val + cargoCard Q J * i.val) /
      cargoCard Q J) = i := by
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.mod_eq_of_lt i.isLt]
  have h2 : cargoAt ((Fintype.equivFin (Cargo Q J) x).val + cargoCard Q J * i.val) = x := by
    unfold cargoAt
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [Fin.val_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [cellAt, hval, h1, h2]

theorem pairAt_cellIndex (n : ℕ) (a b : Cell (MachineTile Q J n × Bool)) :
    pairAt n ((cellIndex n a).val * gadgetDim Q J n + (cellIndex n b).val) = (a, b) := by
  have hlt := (cellIndex n b).isLt
  have hpos : 0 < gadgetDim Q J n := (Nat.zero_le _).trans_lt hlt
  unfold pairAt
  rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hlt, cellAt_cellIndex, cellAt_cellIndex]

noncomputable def machineEntry (M : Counter.Machine Q J) (r : J) (n i j : ℕ) : ℚ :=
  gadgetEntry (machineRel M r n) (vacuumTile Q J n) (pairAt n i) (pairAt n j)

noncomputable def gadgetData (M : Counter.Machine Q J) (r : J) (n : ℕ) : List (ℚ × ℚ) :=
  let D := gadgetDim Q J n * gadgetDim Q J n
  (List.range (D * D)).map fun k => (machineEntry M r n (k / D) (k % D), 0)

theorem gadgetData_length (M : Counter.Machine Q J) (r : J) (n : ℕ) :
    (gadgetData M r n).length =
      (gadgetDim Q J n * gadgetDim Q J n) * (gadgetDim Q J n * gadgetDim Q J n) := by
  simp [gadgetData]

theorem gadgetData_getD (M : Counter.Machine Q J) (r : J) (n : ℕ) {i j : ℕ}
    (hi : i < gadgetDim Q J n * gadgetDim Q J n) (hj : j < gadgetDim Q J n * gadgetDim Q J n) :
    (gadgetData M r n).getD (i * (gadgetDim Q J n * gadgetDim Q J n) + j) (0, 0) =
      (machineEntry M r n i j, 0) := by
  have hlt : i * (gadgetDim Q J n * gadgetDim Q J n) + j <
      (gadgetDim Q J n * gadgetDim Q J n) * (gadgetDim Q J n * gadgetDim Q J n) := by nlinarith
  rw [List.getD_eq_getElem _ _ (by rw [gadgetData_length]; exact hlt)]
  simp only [gadgetData, List.getElem_map, List.getElem_range]
  rw [mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj]

end Machine

section Primitive

theorem primrec_of_key {α β K : Type*} [Primcodable α] [Primcodable β] [Primcodable K]
    [Finite K] [Inhabited β] {key : α → K} (hkey : Primrec key) {f : α → β}
    (h : ∀ a b, key a = key b → f a = f b) : Primrec f := by
  classical
  let F : K → β := fun k => if h : ∃ a, key a = k then f h.choose else default
  refine ((Primrec.dom_finite F).comp hkey).of_eq fun a => ?_
  have hex : ∃ b, key b = key a := ⟨a, rfl⟩
  simp only [F]
  rw [dite_eq_left hex]
  exact h _ _ hex.choose_spec

theorem primrec_finOfNat (c : ℕ) [NeZero c] : Primrec (Fin.ofNat c) :=
  Primrec.fin_val_iff.mp
    ((Primrec.nat_mod.comp Primrec.id (Primrec.const c)).of_eq fun m => (Fin.val_ofNat c m).symm)

abbrev EntryKey (c : ℕ) :=
  (Bool × Bool × Bool × Bool × Bool × Bool × Bool) × Fin c × Fin c × Fin c × Fin c

def entryKey (c : ℕ) [NeZero c] (p : ℕ × ℕ × ℕ) : EntryKey c :=
  let d := (p.1 + 1) * c
  let i₁ := p.2.1 / d / c % (p.1 + 1)
  let i₂ := p.2.1 % d / c % (p.1 + 1)
  let i₃ := p.2.2 / d / c % (p.1 + 1)
  let i₄ := p.2.2 % d / c % (p.1 + 1)
  ((decide (i₁ = i₂), decide (i₁ = i₂ + 1), decide (i₁ = 0), decide (i₂ = 0), decide (i₂ = p.1),
    decide (i₁ = i₃), decide (i₂ = i₄)), Fin.ofNat c (p.2.1 / d), Fin.ofNat c (p.2.1 % d),
    Fin.ofNat c (p.2.2 / d), Fin.ofNat c (p.2.2 % d))

theorem primrec_entryKey (c : ℕ) [NeZero c] : Primrec (entryKey c) := by
  have hn : Primrec fun p : ℕ × ℕ × ℕ => p.1 + 1 := Primrec.succ.comp Primrec.fst
  have hd : Primrec fun p : ℕ × ℕ × ℕ => (p.1 + 1) * c :=
    Primrec.nat_mul.comp hn (Primrec.const c)
  have hi : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hpos : ∀ {f : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p / c % (p.1 + 1) :=
    fun hf => Primrec.nat_mod.comp (Primrec.nat_div.comp hf (Primrec.const c)) hn
  have h₁ := Primrec.nat_div.comp hi hd
  have h₂ := Primrec.nat_mod.comp hi hd
  have h₃ := Primrec.nat_div.comp hj hd
  have h₄ := Primrec.nat_mod.comp hj hd
  have heq : ∀ {f g : ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun p => decide (f p = g p) := fun hf hg => (Primrec.eq.comp hf hg).decide
  have hres := primrec_finOfNat c
  exact ((heq (hpos h₁) (hpos h₂)).pair ((heq (hpos h₁) (Primrec.succ.comp (hpos h₂))).pair
    ((heq (hpos h₁) (Primrec.const 0)).pair ((heq (hpos h₂) (Primrec.const 0)).pair
      ((heq (hpos h₂) Primrec.fst).pair ((heq (hpos h₁) (hpos h₃)).pair
        (heq (hpos h₂) (hpos h₄)))))))).pair
    ((hres.comp h₁).pair ((hres.comp h₂).pair ((hres.comp h₃).pair (hres.comp h₄))))

variable {Q J : Type} [Fintype Q] [Fintype J] [DecidableEq J]

theorem primrec_machineEntry (M : Counter.Machine Q J) (r : J) :
    Primrec fun p : ℕ × ℕ × ℕ => machineEntry M r p.1 p.2.1 p.2.2 := by
  refine primrec_of_key (primrec_entryKey (cargoCard Q J)) ?_
  rintro ⟨n, i, j⟩ ⟨m, k, l⟩ h
  simp only [entryKey, Prod.mk.injEq, decide_eq_decide] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, r1, r2, r3, r4⟩ := h
  have c1 : (cargoAt (i / gadgetDim Q J n) : Cargo Q J) = cargoAt (k / gadgetDim Q J m) :=
    congrArg (Fintype.equivFin (Cargo Q J)).symm r1
  have c2 : (cargoAt (i % gadgetDim Q J n) : Cargo Q J) = cargoAt (k % gadgetDim Q J m) :=
    congrArg (Fintype.equivFin (Cargo Q J)).symm r2
  have c3 : (cargoAt (j / gadgetDim Q J n) : Cargo Q J) = cargoAt (l / gadgetDim Q J m) :=
    congrArg (Fintype.equivFin (Cargo Q J)).symm r3
  have c4 : (cargoAt (j % gadgetDim Q J n) : Cargo Q J) = cargoAt (l % gadgetDim Q J m) :=
    congrArg (Fintype.equivFin (Cargo Q J)).symm r4
  simp only [machineEntry, pairAt, cellAt, c1, c2, c3, c4]
  exact machineEntry_congr M r _ _ _ _ h1 h2 h3 h4 h5 h6 h7

theorem primrec_gadgetDim : Primrec (gadgetDim Q J) :=
  Primrec.nat_mul.comp Primrec.succ (Primrec.const _)

theorem primrec_gadgetData (M : Counter.Machine Q J) (r : J) : Primrec (gadgetData M r) := by
  have hD : Primrec fun n => gadgetDim Q J n * gadgetDim Q J n :=
    Primrec.nat_mul.comp primrec_gadgetDim primrec_gadgetDim
  have hentry : Primrec₂ fun n k : ℕ =>
      (machineEntry M r n (k / (gadgetDim Q J n * gadgetDim Q J n))
        (k % (gadgetDim Q J n * gadgetDim Q J n)), (0 : ℚ)) :=
    ((primrec_machineEntry M r).comp (Primrec.fst.pair
      ((Primrec.nat_div.comp Primrec.snd (hD.comp Primrec.fst)).pair
        (Primrec.nat_mod.comp Primrec.snd (hD.comp Primrec.fst))))).pair (Primrec.const 0)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp hD hD)) hentry

end Primitive

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.pairAt_cellIndex
assert_pure_kernel PhysProof.SpectralGap.gadgetData_getD
assert_pure_kernel PhysProof.SpectralGap.primrec_gadgetData
