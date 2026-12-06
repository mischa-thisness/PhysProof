import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Clock Representation (the clock is an additive character) — The "clock" algorithm that grokked modular-addition networks converge. -/

set_option linter.style.longLine false

namespace PhysProof.Interpretability

theorem clock_hom (n : ℕ) [NeZero n] (a b : ZMod n) :
    ZMod.toCircle (a + b) = ZMod.toCircle a * ZMod.toCircle b :=
  AddChar.map_add_eq_mul _ a b

theorem clock_faithful (n : ℕ) [NeZero n] :
    Function.Injective (ZMod.toCircle : ZMod n → Circle) :=
  ZMod.injective_toCircle

theorem clock_zero (n : ℕ) [NeZero n] : ZMod.toCircle (0 : ZMod n) = 1 :=
  AddChar.map_zero_eq_one _

theorem clock_readout_identity (w a b c : ℝ) :
    Real.cos (w * (a + b - c)) =
      (Real.cos (w * a) * Real.cos (w * b) - Real.sin (w * a) * Real.sin (w * b)) * Real.cos (w * c)
      + (Real.cos (w * a) * Real.sin (w * b) + Real.sin (w * a) * Real.cos (w * b)) * Real.sin (w * c) := by
  have h : w * (a + b - c) = (w * a + w * b) - w * c := by ring
  rw [h, Real.cos_sub, Real.cos_add, Real.sin_add]
  ring

theorem clock_readout_le_one (w a b : ℝ) :
    (∀ c : ℝ, Real.cos (w * (a + b - c)) ≤ 1) ∧ Real.cos (w * (a + b - (a + b))) = 1 :=
  ⟨fun _ => Real.cos_le_one _, by simp⟩

theorem circles_forget_magnitude_general {m : ℕ} (T : Fin m → ℕ) (i : Fin m) :
    ((∏ j, T j : ℕ) : ZMod (T i)) = 0 :=
  (CharP.cast_eq_zero_iff (ZMod (T i)) (T i) _).mpr
    (Finset.dvd_prod_of_mem T (Finset.mem_univ i))

theorem circles_forget_magnitude (a b : ℕ) :
    ((a * b : ℕ) : ZMod a) = 0 ∧ ((a * b : ℕ) : ZMod b) = 0 :=
  ⟨(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right a b),
   (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left b a)⟩

theorem torus_not_injective {m : ℕ} (T : Fin m → ℕ) (hT : ∀ i, 0 < T i) :
    ¬ Function.Injective (fun k : ℕ => fun i : Fin m => ((k : ℕ) : ZMod (T i))) := by
  intro h
  have h0 := @h (∏ j, T j) 0 (by
    funext i
    simp [circles_forget_magnitude_general T i])
  exact (Finset.prod_pos (fun i _ => hT i)).ne' h0

noncomputable def helix {m : ℕ} (T : Fin m → ℕ) (k : ℕ) : ℝ × (Fin m → ℝ × ℝ) :=
  ((k : ℝ), fun i => (Real.cos (2 * Real.pi * k / T i), Real.sin (2 * Real.pi * k / T i)))

theorem helix_injective {m : ℕ} (T : Fin m → ℕ) : Function.Injective (helix T) := by
  intro k₁ k₂ h
  have h1 : ((k₁ : ℕ) : ℝ) = (k₂ : ℕ) := congrArg Prod.fst h
  exact Nat.cast_injective h1

theorem helix_circle_periodic {m : ℕ} (T : Fin m → ℕ) (i : Fin m) (hT : T i ≠ 0) (k : ℕ) :
    (helix T (k + T i)).2 i = (helix T k).2 i := by
  have hT' : (T i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have key : 2 * Real.pi * ((k + T i : ℕ) : ℝ) / T i = 2 * Real.pi * k / T i + 2 * Real.pi := by
    push_cast
    field_simp
  simp only [helix, key, Real.cos_add_two_pi, Real.sin_add_two_pi]

def linearEmbedding {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (k : ℕ) : E :=
  a + (k : ℝ) • b

theorem parallelogram_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (hb : b ≠ 0)
    (i j m n : ℕ) :
    linearEmbedding a b i + linearEmbedding a b j = linearEmbedding a b m + linearEmbedding a b n
      ↔ i + j = m + n := by
  constructor
  · intro h
    simp only [linearEmbedding] at h
    have h2 : (a + a) + ((i : ℝ) • b + (j : ℝ) • b) = (a + a) + ((m : ℝ) • b + (n : ℝ) • b) := by
      calc (a + a) + ((i : ℝ) • b + (j : ℝ) • b) = a + (i : ℝ) • b + (a + (j : ℝ) • b) := by abel
        _ = a + (m : ℝ) • b + (a + (n : ℝ) • b) := h
        _ = (a + a) + ((m : ℝ) • b + (n : ℝ) • b) := by abel
    have h3 := add_left_cancel h2
    rw [← add_smul, ← add_smul] at h3
    have h4 : ((i + j : ℕ) : ℝ) • b = ((m + n : ℕ) : ℝ) • b := by push_cast; exact h3
    exact Nat.cast_injective (smul_left_injective ℝ hb h4)
  · intro h
    simp only [linearEmbedding]
    have h1 : ((i : ℝ) + j) • b = ((m : ℝ) + n) • b := by
      rw [← Nat.cast_add, ← Nat.cast_add, h]
    rw [add_smul, add_smul] at h1
    calc a + (i : ℝ) • b + (a + (j : ℝ) • b) = (a + a) + ((i : ℝ) • b + (j : ℝ) • b) := by abel
      _ = (a + a) + ((m : ℝ) • b + (n : ℝ) • b) := by rw [h1]
      _ = a + (m : ℝ) • b + (a + (n : ℝ) • b) := by abel

example : ZMod.toCircle ((2 : ZMod 5) + 3) = ZMod.toCircle (2 : ZMod 5) * ZMod.toCircle (3 : ZMod 5) :=
  clock_hom 5 2 3

example : ((10 : ℕ) : ZMod 5) = 0 := by decide
example : ((10 : ℕ) : ZMod 2) = 0 := by decide
example : ((2 * 5 : ℕ) : ZMod 2) = 0 ∧ ((2 * 5 : ℕ) : ZMod 5) = 0 := circles_forget_magnitude 2 5

example : ¬ Function.Injective
    (fun k : ℕ => fun i : Fin 4 => ((k : ℕ) : ZMod (![2, 5, 10, 100] i))) :=
  torus_not_injective ![2, 5, 10, 100] (by decide)
example : Function.Injective (helix ![2, 5, 10, 100]) := helix_injective _

example : Real.cos (1 * (2 + 3 - (2 + 3))) = 1 := (clock_readout_le_one 1 2 3).2

example : linearEmbedding (0 : ℝ) 1 2 + linearEmbedding (0 : ℝ) 1 3
    = linearEmbedding (0 : ℝ) 1 1 + linearEmbedding (0 : ℝ) 1 4 :=
  (parallelogram_iff (0 : ℝ) 1 one_ne_zero 2 3 1 4).mpr rfl
example : ¬ (linearEmbedding (0 : ℝ) 1 2 + linearEmbedding (0 : ℝ) 1 3
    = linearEmbedding (0 : ℝ) 1 1 + linearEmbedding (0 : ℝ) 1 5) := fun h => by
  have := (parallelogram_iff (0 : ℝ) 1 one_ne_zero 2 3 1 5).mp h
  omega

end PhysProof.Interpretability

namespace PhysProof.Interpretability
assert_no_sorry clock_hom
assert_no_sorry clock_faithful
assert_no_sorry clock_zero
assert_no_sorry clock_readout_identity
assert_no_sorry clock_readout_le_one
assert_no_sorry circles_forget_magnitude_general
assert_no_sorry circles_forget_magnitude
assert_no_sorry torus_not_injective
assert_no_sorry helix_injective
assert_no_sorry helix_circle_periodic
assert_no_sorry parallelogram_iff
assert_pure_kernel clock_hom
assert_pure_kernel clock_faithful
assert_pure_kernel clock_zero
assert_pure_kernel clock_readout_identity
assert_pure_kernel clock_readout_le_one
assert_pure_kernel circles_forget_magnitude_general
assert_pure_kernel circles_forget_magnitude
assert_pure_kernel torus_not_injective
assert_pure_kernel helix_injective
assert_pure_kernel helix_circle_periodic
assert_pure_kernel parallelogram_iff
end PhysProof.Interpretability
