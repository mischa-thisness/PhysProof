import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Periodic
import PhysProof.Util.AssertPureKernel

/-! Torus Tilings — Tilings of wrapped square grids and of doubly periodic patterns. -/

namespace PhysProof.SpectralGap

structure TileRel (A : Type*) where
  H : A → A → Prop
  V : A → A → Prop

variable {A : Type*}

def TileRel.TilesTorus (R : TileRel A) (L : ℕ) : Prop :=
  ∃ t : ZMod L → ZMod L → A,
    (∀ x y, R.H (t x y) (t (x + 1) y)) ∧ ∀ x y, R.V (t x y) (t x (y + 1))

theorem TileRel.TilesTorus.mul {R : TileRel A} {L : ℕ} (h : R.TilesTorus L) (k : ℕ) :
    R.TilesTorus (k * L) := by
  obtain ⟨t, hH, hV⟩ := h
  let π : ZMod (k * L) →+* ZMod L := ZMod.castHom (Dvd.intro_left k rfl) (ZMod L)
  refine ⟨fun x y => t (π x) (π y), fun x y => ?_, fun x y => ?_⟩
  · simpa only [map_add, map_one] using hH (π x) (π y)
  · simpa only [map_add, map_one] using hV (π x) (π y)

theorem periodic_val_add_one {P : ℕ} [NeZero P] {β : Type*} {g : ℕ → β}
    (hg : Function.Periodic g P) (x : ZMod P) : g (x + 1).val = g (x.val + 1) := by
  have h : (x + 1).val = (x.val + 1) % P := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h, hg.map_mod_nat]

theorem TileRel.tilesTorus_of_periodic {R : TileRel A} {P : ℕ} (hP : 0 < P) (t : ℕ → ℕ → A)
    (hH : ∀ x y, R.H (t x y) (t (x + 1) y)) (hV : ∀ x y, R.V (t x y) (t x (y + 1)))
    (hx : ∀ y, Function.Periodic (fun x => t x y) P) (hy : ∀ x, Function.Periodic (t x) P) :
    R.TilesTorus P := by
  have : NeZero P := ⟨hP.ne'⟩
  refine ⟨fun x y => t x.val y.val, fun x y => ?_, fun x y => ?_⟩
  · have h := periodic_val_add_one (hx y.val) x
    simp only at h ⊢
    rw [h]
    exact hH _ _
  · have h := periodic_val_add_one (hy x.val) y
    simp only at h ⊢
    rw [h]
    exact hV _ _

theorem zmod_induction_add {L : ℕ} [NeZero L] {p : ZMod L → Prop} (x₀ : ZMod L) (h0 : p x₀)
    (hs : ∀ x, p x → p (x + 1)) (x : ZMod L) : p x := by
  have key : ∀ k : ℕ, p (x₀ + k) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := hs _ ih
      rwa [add_assoc, ← Nat.cast_succ] at h
  have h := key (x - x₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

theorem zmod_induction_sub {L : ℕ} [NeZero L] {p : ZMod L → Prop} (x₀ : ZMod L) (h0 : p x₀)
    (hs : ∀ x, p (x + 1) → p x) (x : ZMod L) : p x := by
  have h := zmod_induction_add (p := fun z => p (-z)) (-x₀) (by simpa using h0)
    (fun z hz => hs _ (by simpa using hz)) (-x)
  simpa using h

theorem zmod_const_of_succ {L : ℕ} [NeZero L] {β : Type*} {f : ZMod L → β}
    (h : ∀ x, f (x + 1) = f x) (x y : ZMod L) : f x = f y :=
  zmod_induction_add (p := fun z => f z = f y) y rfl (fun z hz => (h z).trans hz) x

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.TileRel.TilesTorus.mul
assert_pure_kernel PhysProof.SpectralGap.TileRel.tilesTorus_of_periodic
