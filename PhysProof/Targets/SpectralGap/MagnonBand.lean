import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PhysProof.Targets.SpectralGap.BondMatrix

/-! Magnon Band — A spin swap on every bond gives each valid layout a band of spin waves. -/

namespace PhysProof.SpectralGap

open Finset

variable {A : Type*} {R : TileRel A} {L : ℕ}

section Terms

def TileRel.withSpin (R : TileRel A) : TileRel (A × Bool) where
  H a b := R.H a.1 b.1
  V a b := R.V a.1 b.1

theorem VacuumFree.withSpin {a₀ : A} (h : VacuumFree R a₀) :
    VacuumFree R.withSpin (a₀, false) where
  hl a := h.hl a.1
  hr a := h.hr a.1
  vl a := h.vl a.1
  vr a := h.vr a.1

theorem withSpin_tilesTorus_iff : R.withSpin.TilesTorus L ↔ R.TilesTorus L :=
  ⟨fun ⟨t, h⟩ => ⟨fun x y => (t x y).1, h⟩, fun ⟨t, h⟩ => ⟨fun x y => (t x y, false), h⟩⟩

def setSpin (c : Cell (A × Bool)) (m : Bool) : Cell (A × Bool) := (((c.1.1.1, m), c.1.2), c.2)

def cellSwap (p : Cell (A × Bool) × Cell (A × Bool)) : Cell (A × Bool) × Cell (A × Bool) :=
  (setSpin p.1 p.2.1.1.2, setSpin p.2 p.1.1.1.2)

theorem cellSwap_involutive : Function.Involutive (cellSwap (A := A)) := fun _ => rfl

noncomputable def termPenalty (R : TileRel A) (a₀ : A) :
    Bond L × Bool → Config (A × Bool) L → ℚ
  | (e, false) => bondPenalty R.withSpin (a₀, false) e
  | (_, true) => 0

noncomputable def termMove (R : TileRel A) :
    Bond L × Bool → Config (A × Bool) L → Config (A × Bool) L
  | (e, false) => bondFlip R.withSpin e
  | (e, true) => onPair cellSwap e

noncomputable def gadgetEntry (R : TileRel A) (a₀ : A)
    (p p' : Cell (A × Bool) × Cell (A × Bool)) : ℚ :=
  pairEntry (fun q => cellPenalty R.withSpin (a₀, false) q.1 q.2) (cellFlip R.withSpin) p p' +
    pairEntry 0 cellSwap p p'

theorem gadgetEntry_symm (R : TileRel A) (a₀ : A) (p p' : Cell (A × Bool) × Cell (A × Bool)) :
    gadgetEntry R a₀ p p' = gadgetEntry R a₀ p' p := by
  unfold gadgetEntry
  rw [pairEntry_symm _ (cellFlip_involutive _), pairEntry_symm _ cellSwap_involutive]

open Classical in
theorem gadgetEntry_config [DecidableEq (Config (A × Bool) L)] (R : TileRel A) (a₀ : A)
    (hL : 2 ≤ L) (s t : Config (A × Bool) L) (b : Bond L) :
    (if ∀ i, i ≠ bondSrc b → i ≠ bondTgt b → s i = t i then
      gadgetEntry R a₀ (s (bondSrc b), s (bondTgt b)) (t (bondSrc b), t (bondTgt b)) else 0) =
      ∑ c : Bool, ((if s = t then termPenalty R a₀ (b, c) s else 0) +
        ((if s = t then 1 else 0) - (if termMove R (b, c) s = t then 1 else 0)) / 2) := by
  have h1 := pairEntry_config (fun q => cellPenalty R.withSpin (a₀, false) q.1 q.2)
    (cellFlip R.withSpin) hL s t b
  have h2 := pairEntry_config 0 cellSwap hL s t b
  rw [Fintype.sum_bool, add_comm]
  refine Eq.trans ?_ (congrArg₂ (· + ·) h1 h2)
  unfold gadgetEntry
  split_ifs <;> simp

theorem termPenalty_nonneg (a₀ : A) (b : Bond L × Bool) (s : Config (A × Bool) L) :
    0 ≤ termPenalty R a₀ b s := by
  obtain ⟨e, _ | _⟩ := b
  · exact bondPenalty_nonneg _ _ _
  · exact le_rfl

theorem termMove_involutive (hL : 2 ≤ L) (b : Bond L × Bool) :
    Function.Involutive (termMove R b : Config (A × Bool) L → Config (A × Bool) L) := by
  obtain ⟨e, _ | _⟩ := b
  · exact bondFlip_involutive hL e
  · exact onPair_involutive cellSwap_involutive hL e

theorem vacuum_term {a₀ : A} (hv : VacuumFree R a₀) (hL : 2 ≤ L) (b : Bond L × Bool) :
    termPenalty R a₀ b (vacuumConfig (a₀, false) L) = 0 ∧
      termMove R b (vacuumConfig (a₀, false) L) = vacuumConfig (a₀, false) L := by
  obtain ⟨e, _ | _⟩ := b
  · exact vacuum_zero_mode hv.withSpin e
  · exact ⟨rfl, pair_ext (b := e) (fun i h₁ h₂ => onPair_other _ _ h₁ h₂) (onPair_ends _ hL _ _)⟩

theorem spun_energy_ge [Fintype A] [NeZero L] {a₀ : A} (hv : VacuumFree R a₀) (hL : 2 ≤ L)
    (hno : ¬ (3 ∣ L ∧ R.TilesTorus L)) (v : Config (A × Bool) L → ℂ)
    (hv0 : v (vacuumConfig (a₀, false) L) = 0) :
    (∑ s, ‖v s‖ ^ 2) / 2 ≤ ∑ b : Bond L × Bool,
      bondForm (fun s => (termPenalty R a₀ b s : ℝ)) (termMove R b) v := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  refine le_add_of_nonneg_of_le (sum_nonneg fun e _ => bondForm_nonneg (fun s => ?_) _ _)
    (gadget_energy_ge hv.withSpin hL (by rwa [withSpin_tilesTorus_iff]) v hv0)
  exact_mod_cast termPenalty_nonneg a₀ (e, true) s

end Terms

section Waves

def Paired (R : TileRel A) (s : Config (A × Bool) L) : Prop :=
  ∀ e : Bond L, kindAt R.withSpin e s = some e.2 ∧
    (s (bondSrc e)).2 (false, e.2) = (s (bondTgt e)).2 (true, e.2)

theorem Paired.flip (hL : 2 ≤ L) {s : Config (A × Bool) L} (h : Paired R s) (e : Bond L) :
    Paired R (bondFlip R.withSpin e s) := by
  intro e'
  refine ⟨by rw [kindAt_bondFlip hL]; exact (h e').1, ?_⟩
  rw [bondFlip_bit hL (h e).1, bondFlip_bit hL (h e).1, (h e').2]
  obtain ⟨⟨x, y⟩, b⟩ := e
  obtain ⟨⟨x', y'⟩, b'⟩ := e'
  cases b <;> cases b' <;> simp [bondSrc, bondTgt]

theorem swap_apply (hL : 2 ≤ L) (e : Bond L) (s : Config (A × Bool) L) (i : Site L) :
    onPair cellSwap e s i =
      setSpin (s i) (s (Equiv.swap (bondSrc e) (bondTgt e) i)).1.1.2 := by
  have h := onPair_ends cellSwap hL e s
  by_cases h₁ : i = bondSrc e
  · subst h₁
    rw [Equiv.swap_apply_left]
    exact congrArg Prod.fst h
  · by_cases h₂ : i = bondTgt e
    · subst h₂
      rw [Equiv.swap_apply_right]
      exact congrArg Prod.snd h
    · rw [onPair_other _ _ h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      rfl

theorem Paired.swap (hL : 2 ≤ L) {s : Config (A × Bool) L} (h : Paired R s) (e : Bond L) :
    Paired R (onPair cellSwap e s) := by
  intro e'
  rw [swap_apply hL, swap_apply hL]
  refine ⟨?_, (h e').2⟩
  rw [kindAt, swap_apply hL, swap_apply hL]
  exact (h e').1

def Carries (R : TileRel A) (s : Config (A × Bool) L) (i : Site L) : Prop :=
  Paired R s ∧ ∀ j, (s j).1.1.2 = true ↔ j = i

theorem Carries.unique {s : Config (A × Bool) L} {i j : Site L} (h : Carries R s i)
    (h' : Carries R s j) : i = j :=
  (h'.2 i).mp ((h.2 i).mpr rfl)

def hop : Bond L × Bool → Site L → Site L
  | (_, false) => id
  | (e, true) => Equiv.swap (bondSrc e) (bondTgt e)

theorem Carries.move (hL : 2 ≤ L) {s : Config (A × Bool) L} {i : Site L} (h : Carries R s i)
    (b : Bond L × Bool) : Carries R (termMove R b s) (hop b i) := by
  obtain ⟨e, _ | _⟩ := b
  · refine ⟨h.1.flip hL e, fun j => ?_⟩
    simp only [termMove, bondFlip_label hL]
    exact h.2 j
  · refine ⟨h.1.swap hL e, fun j => ?_⟩
    simp only [termMove, swap_apply hL, setSpin, h.2, hop]
    exact Equiv.swap_apply_eq_iff

open Classical in
noncomputable def wave (R : TileRel A) (f : Site L → ℂ) (s : Config (A × Bool) L) : ℂ :=
  if h : ∃ i, Carries R s i then f h.choose else 0

theorem wave_of_carries {s : Config (A × Bool) L} {i : Site L} (h : Carries R s i)
    (f : Site L → ℂ) : wave R f s = f i := by
  have hex : ∃ i, Carries R s i := ⟨i, h⟩
  rw [wave, dite_eq_left hex, hex.choose_spec.unique h]

theorem wave_eigen [NeZero L] (hL : 2 ≤ L) (a₀ : A) {f : Site L → ℂ} {μ : ℂ}
    (hf : ∀ i, ∑ e : Bond L, (f i - f (Equiv.swap (bondSrc e) (bondTgt e) i)) / 2 = μ * f i)
    (s : Config (A × Bool) L) :
    ∑ b : Bond L × Bool, ((((termPenalty R a₀ b s : ℚ) : ℝ) : ℂ) * wave R f s +
      (wave R f s - wave R f (termMove R b s)) / 2) = μ * wave R f s := by
  by_cases h : ∃ i, Carries R s i
  · obtain ⟨i, hi⟩ := h
    have hb : ∀ b : Bond L × Bool, (((termPenalty R a₀ b s : ℚ) : ℝ) : ℂ) * wave R f s +
        (wave R f s - wave R f (termMove R b s)) / 2 = (f i - f (hop b i)) / 2 := by
      intro b
      have hp : termPenalty R a₀ b s = 0 := by
        obtain ⟨e, _ | _⟩ := b
        · change bondPenalty R.withSpin (a₀, false) e s = 0
          rw [bondPenalty_of_some _ (hi.1 e).1, ite_eq_left (hi.1 e).2]
        · rfl
      rw [wave_of_carries hi, wave_of_carries (hi.move hL b), hp]
      simp
    rw [sum_congr rfl fun b _ => hb b, Fintype.sum_prod_type_right, Fintype.sum_bool,
      wave_of_carries hi, ← hf i]
    simp [hop]
  · have hz : ∀ s' : Config (A × Bool) L, (¬ ∃ i, Carries R s' i) → wave R f s' = 0 :=
      fun s' h' => by rw [wave, dite_eq_right h']
    have hm : ∀ b : Bond L × Bool, ¬ ∃ i, Carries R (termMove R b s) i := fun b ⟨i, hi⟩ =>
      h ⟨_, by simpa only [termMove_involutive hL b s] using hi.move hL b⟩
    simp [hz _ h, fun b => hz _ (hm b)]

noncomputable def planeWave (L k : ℕ) [NeZero L] (i : Site L) : ℂ :=
  ZMod.stdAddChar ((k : ZMod L) * i.1)

theorem stdAddChar_add_neg (L k : ℕ) [NeZero L] :
    ZMod.stdAddChar (k : ZMod L) + ZMod.stdAddChar (-(k : ZMod L)) =
      2 * (Real.cos (2 * Real.pi * k / L) : ℂ) := by
  have h1 := ZMod.stdAddChar_coe (N := L) (k : ℤ)
  have h2 := ZMod.stdAddChar_coe (N := L) (-(k : ℤ))
  push_cast at h1 h2 ⊢
  rw [h1, h2, Complex.two_cos]
  congr 2 <;> ring

theorem planeWave_eigen [NeZero L] (hL : 2 ≤ L) (k : ℕ) (i : Site L) :
    ∑ e : Bond L, (planeWave L k i - planeWave L k (Equiv.swap (bondSrc e) (bondTgt e) i)) / 2 =
      ((1 - Real.cos (2 * Real.pi * k / L) : ℝ) : ℂ) * planeWave L k i := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨x, y⟩ := i
  have hflat : ∀ p : Site L, (planeWave L k (x, y) - planeWave L k
      (Equiv.swap (bondSrc (p, false)) (bondTgt (p, false)) (x, y))) / 2 = 0 := by
    intro p
    have h : (Equiv.swap (bondSrc (p, false)) (bondTgt (p, false)) (x, y)).1 = x := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact (congrArg Prod.fst h1).symm
      · exact (congrArg Prod.fst h2).symm
      · rfl
    simp only [planeWave, h, sub_self, zero_div]
  have hne : ((x - 1, y) : Site L) ≠ (x, y) := fun h => by simpa using congrArg Prod.fst h
  have hhop : ∑ p : Site L, (planeWave L k (x, y) - planeWave L k
      (Equiv.swap (bondSrc (p, true)) (bondTgt (p, true)) (x, y))) / 2 =
      (planeWave L k (x, y) - planeWave L k (x - 1, y)) / 2 +
        (planeWave L k (x, y) - planeWave L k (x + 1, y)) / 2 := by
    rw [Fintype.sum_eq_add (x - 1, y) (x, y) hne fun p hp => ?_]
    · simp [bondSrc, bondTgt]
    · rw [Equiv.swap_apply_of_ne_of_ne, sub_self, zero_div]
      · intro h
        refine hp.1 (Prod.ext ?_ ?_)
        · simpa [bondSrc, eq_sub_iff_add_eq] using (congrArg Prod.fst h).symm
        · simpa [bondSrc] using (congrArg Prod.snd h).symm
      · exact fun h => hp.2 h.symm
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, hhop, sum_congr rfl fun p _ => hflat p,
    sum_const_zero, add_zero]
  have h1 : planeWave L k (x + 1, y) = planeWave L k (x, y) * ZMod.stdAddChar (k : ZMod L) := by
    simp only [planeWave]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : planeWave L k (x - 1, y) =
      planeWave L k (x, y) * ZMod.stdAddChar (-(k : ZMod L)) := by
    simp only [planeWave]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h1, h2, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (-(planeWave L k (x, y)) / 2) * stdAddChar_add_neg L k

theorem exists_carries (h : R.TilesTorus L) (h3 : 3 ∣ L) (i : Site L) :
    ∃ s : Config (A × Bool) L, Carries R s i := by
  obtain ⟨l, hl⟩ := exists_layout h h3
  exact ⟨fun j => ((((l j).1, decide (j = i)), (l j).2), fun _ => false),
    fun e => ⟨hl e, rfl⟩, fun j => decide_eq_true_iff⟩

theorem exists_band_vector [NeZero L] (hL : 2 ≤ L) (h : R.TilesTorus L) (h3 : 3 ∣ L) (a₀ : A)
    (k : ℕ) : ∃ w : Config (A × Bool) L → ℂ, w ≠ 0 ∧ ∀ s, ∑ b : Bond L × Bool,
      ((((termPenalty R a₀ b s : ℚ) : ℝ) : ℂ) * w s + (w s - w (termMove R b s)) / 2) =
        ((1 - Real.cos (2 * Real.pi * k / L) : ℝ) : ℂ) * w s := by
  refine ⟨wave R (planeWave L k), fun h0 => ?_, wave_eigen hL a₀ (planeWave_eigen hL k)⟩
  obtain ⟨s, hs⟩ := exists_carries h h3 (0, 0)
  have h1 := congrFun h0 s
  rw [wave_of_carries hs] at h1
  simp [planeWave] at h1

end Waves

theorem exists_band_near (hL : 0 < L) {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    ∃ k : ℕ, |1 - Real.cos (2 * Real.pi * k / L) - x| ≤ 2 * Real.pi / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hπ := Real.pi_pos
  set θ := Real.arccos (1 - x)
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hcos : Real.cos θ = 1 - x := Real.cos_arccos (by linarith) (by linarith)
  refine ⟨⌊θ * L / (2 * Real.pi)⌋₊, ?_⟩
  have hle : (⌊θ * L / (2 * Real.pi)⌋₊ : ℝ) ≤ θ * L / (2 * Real.pi) := Nat.floor_le (by positivity)
  have hlt := Nat.lt_floor_add_one (θ * L / (2 * Real.pi))
  generalize (⌊θ * L / (2 * Real.pi)⌋₊ : ℝ) = k at hle hlt
  rw [le_div_iff₀ (by positivity)] at hle
  rw [div_lt_iff₀ (by positivity)] at hlt
  have hd : |θ - 2 * Real.pi * k / L| ≤ 2 * Real.pi / L := by
    rw [show θ - 2 * Real.pi * k / L = (θ * L - k * (2 * Real.pi)) / L by field_simp,
      abs_div, abs_of_pos hL', div_le_div_iff_of_pos_right hL', abs_le]
    constructor <;> linarith
  calc |1 - Real.cos (2 * Real.pi * k / L) - x|
      = |Real.cos θ - Real.cos (2 * Real.pi * k / L)| := by rw [hcos]; congr 1; ring
    _ ≤ |θ - 2 * Real.pi * k / L| := Real.abs_cos_sub_cos_le _ _
    _ ≤ 2 * Real.pi / L := hd

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.spun_energy_ge
assert_pure_kernel PhysProof.SpectralGap.exists_band_vector
assert_pure_kernel PhysProof.SpectralGap.exists_band_near
