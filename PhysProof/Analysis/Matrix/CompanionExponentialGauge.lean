import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import PhysProof.Util.AssertPureKernel

/-! Companion Exponential Gauge — Pascal gauge conjugation of companion matrices. -/

set_option linter.style.longLine false

open _root_.Matrix Finset

namespace PhysProof.Analysis.Matrix.CompanionExponentialGauge

section CommRing

variable {R : Type*} [CommRing R]

def pascalGauge (m : ℕ) (z : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if j.val ≤ i.val then (Nat.choose i.val j.val : R) * z ^ (i.val - j.val) else 0

def jordanShift (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

def companionMatrix {m : ℕ} (a : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  jordanShift (m + 1) + Matrix.vecMulVec (Pi.single (Fin.last m) 1) a

def gaugeResidual {m : ℕ} (a : Fin (m + 1) → R) (z : R) (j : Fin (m + 1)) : R :=
  (∑ k : Fin (m + 1),
    if j.val ≤ k.val then a k * ((Nat.choose k.val j.val : R) * z ^ (k.val - j.val)) else 0) -
    (Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)

def gaugeDefect {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.vecMulVec (Pi.single (Fin.last m) 1) (gaugeResidual a z)

noncomputable def companionPoly {m : ℕ} (a : Fin (m + 1) → R) : Polynomial R :=
  Polynomial.X ^ (m + 1) - ∑ k : Fin (m + 1), Polynomial.C (a k) * Polynomial.X ^ k.val

theorem pascalGauge_apply (m : ℕ) (z : R) (i j : Fin m) :
    pascalGauge m z i j =
      if j.val ≤ i.val then (Nat.choose i.val j.val : R) * z ^ (i.val - j.val) else 0 := rfl

theorem pascalGauge_zero (m : ℕ) :
    pascalGauge m (0 : R) = 1 := by
  ext i j
  rw [pascalGauge_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    split_ifs with hle
    · have hpos : 0 < i.val - j.val := Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
      rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
    · rfl

theorem pascalGauge_mul (m : ℕ) (z w : R) :
    pascalGauge m z * pascalGauge m w = pascalGauge m (z + w) := by
  ext i k
  rw [Matrix.mul_apply, pascalGauge_apply]
  by_cases hki : k.val ≤ i.val
  · simp only [hki, ↓reduceIte]
    have hfilt :
        (∑ j : Fin m, pascalGauge m z i j * pascalGauge m w j k) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k.val ≤ j.val ∧ j.val ≤ i.val),
            pascalGauge m z i j * pascalGauge m w j k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
      rcases hj with hlt | hgt
      · simp [pascalGauge_apply, not_le.mpr hlt]
      · simp [pascalGauge_apply, not_le.mpr hgt]
    rw [hfilt]
    have hsum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => k.val ≤ j.val ∧ j.val ≤ i.val),
            pascalGauge m z i j * pascalGauge m w j k) =
          ∑ r ∈ Finset.range (i.val - k.val + 1),
            (Nat.choose i.val (k.val + r) : R) * z ^ (i.val - (k.val + r)) *
              ((Nat.choose (k.val + r) k.val : R) * w ^ r) := by
      refine Finset.sum_nbij (fun j : Fin m => j.val - k.val) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right hj.2 k.val))
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        dsimp only at heq
        have h1 : k.val ≤ j₁.val := hj₁.1
        have h2 : k.val ≤ j₂.val := hj₂.1
        exact Fin.ext (by omega)
      · intro r hr
        have hr' : r ≤ i.val - k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        have hi : i.val < m := i.isLt
        have hki' : k.val ≤ i.val := hki
        have hlt : k.val + r < m := by omega
        refine ⟨⟨k.val + r, hlt⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have h1 := hj.1
        have h2 := hj.2
        simp only [pascalGauge_apply, h2, h1, ↓reduceIte, Nat.add_sub_of_le h1]
    rw [hsum]
    have hterm :
        ∀ r ∈ Finset.range (i.val - k.val + 1),
          (Nat.choose i.val (k.val + r) : R) * z ^ (i.val - (k.val + r)) *
            ((Nat.choose (k.val + r) k.val : R) * w ^ r) =
            (Nat.choose i.val k.val : R) *
              (w ^ r * z ^ (i.val - k.val - r) * (Nat.choose (i.val - k.val) r : R)) := by
      intro r hr
      have hr' : r ≤ i.val - k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hch : Nat.choose i.val (k.val + r) * Nat.choose (k.val + r) k.val =
          Nat.choose i.val k.val * Nat.choose (i.val - k.val) r := by
        have h1 := Nat.choose_mul (n := i.val) (k := k.val + r) (s := k.val)
          (Nat.le_add_right k.val r)
        simpa [Nat.add_sub_cancel_left] using h1
      have hchR : ((Nat.choose i.val (k.val + r) : R) * (Nat.choose (k.val + r) k.val : R)) =
          (Nat.choose i.val k.val : R) * (Nat.choose (i.val - k.val) r : R) := by
        rw [← Nat.cast_mul, hch, Nat.cast_mul]
      have hexp : i.val - (k.val + r) = i.val - k.val - r := by omega
      rw [hexp]
      calc
        (Nat.choose i.val (k.val + r) : R) * z ^ (i.val - k.val - r) *
            ((Nat.choose (k.val + r) k.val : R) * w ^ r)
          = ((Nat.choose i.val (k.val + r) : R) * (Nat.choose (k.val + r) k.val : R)) *
              (w ^ r * z ^ (i.val - k.val - r)) := by ring
        _ = (Nat.choose i.val k.val : R) * (Nat.choose (i.val - k.val) r : R) *
              (w ^ r * z ^ (i.val - k.val - r)) := by rw [hchR]
        _ = (Nat.choose i.val k.val : R) *
              (w ^ r * z ^ (i.val - k.val - r) * (Nat.choose (i.val - k.val) r : R)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow w z (i.val - k.val), add_comm w z]
  · simp only [hki, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j.val ≤ i.val
    · have hkj : ¬ k.val ≤ j.val := fun h => hki (le_trans h hji)
      simp [pascalGauge_apply, hji, hkj]
    · simp [pascalGauge_apply, hji]

theorem pascalGauge_mul_neg (m : ℕ) (z : R) :
    pascalGauge m z * pascalGauge m (-z) = 1 := by
  rw [pascalGauge_mul, add_neg_cancel, pascalGauge_zero]

theorem pascalGauge_neg_mul (m : ℕ) (z : R) :
    pascalGauge m (-z) * pascalGauge m z = 1 := by
  rw [pascalGauge_mul, neg_add_cancel, pascalGauge_zero]

theorem pascalGauge_det (m : ℕ) (z : R) :
    (pascalGauge m z).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [pascalGauge_apply]
  · intro i j hij
    have hlt : j.val < i.val := hij
    simp [Matrix.transpose_apply, pascalGauge_apply, not_le.mpr hlt]

theorem pascalGauge_mulVec_last {m : ℕ} (z : R) :
    Matrix.mulVec (pascalGauge (m + 1) z) (Pi.single (Fin.last m) (1 : R)) =
      Pi.single (Fin.last m) 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last m)]
  · rw [Pi.single_eq_same, mul_one, pascalGauge_apply]
    by_cases hi : i = Fin.last m
    · subst hi
      simp
    · rw [Pi.single_eq_of_ne hi]
      have hlt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => hi (Fin.ext h))
      rw [Fin.val_last]
      simp only [not_le.mpr hlt, ↓reduceIte]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem jordanShift_mul_pascalGauge {m : ℕ} (z : R) :
    jordanShift (m + 1) * pascalGauge (m + 1) z =
      pascalGauge (m + 1) z *
        (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) -
        Matrix.vecMulVec (Pi.single (Fin.last m) 1)
          (fun j => (Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.mul_add, Matrix.add_apply,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hrhs_shift :
      (∑ k : Fin (m + 1), pascalGauge (m + 1) z i k * jordanShift (m + 1) k j) =
        if hj : 0 < j.val then
          pascalGauge (m + 1) z i ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        else 0 := by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin (m + 1))]
      · simp [jordanShift, show j.val - 1 + 1 = j.val by omega]
      · intro k _ hk
        have hne : k.val + 1 ≠ j.val := by
          intro heq
          apply hk
          exact Fin.ext (by dsimp only; omega)
        simp [jordanShift, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k.val + 1 ≠ j.val := by omega
      simp [jordanShift, hne]
  rw [hrhs_shift]
  by_cases hi : i.val < m
  · have hne_last : i ≠ Fin.last m := fun h => by subst h; exact Nat.lt_irrefl m hi
    rw [Pi.single_eq_of_ne hne_last, zero_mul, sub_zero]
    have hlhs :
        (∑ k : Fin (m + 1), jordanShift (m + 1) i k * pascalGauge (m + 1) z k j) =
          pascalGauge (m + 1) z ⟨i.val + 1, Nat.succ_lt_succ hi⟩ j := by
      rw [Finset.sum_eq_single (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (m + 1))]
      · simp [jordanShift]
      · intro k _ hk
        have hne : i.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [jordanShift, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte, pascalGauge_apply]
      by_cases hji : j.val ≤ i.val
      · have hj1 : j.val - 1 ≤ i.val := by omega
        have hj2 : j.val ≤ i.val + 1 := by omega
        simp only [hj2, hj1, hji, ↓reduceIte]
        have hch : Nat.choose (i.val + 1) j.val =
            Nat.choose i.val (j.val - 1) + Nat.choose i.val j.val := by
          cases hj_val : j.val with
          | zero => omega
          | succ r => simpa [Nat.succ_sub_one] using Nat.choose_succ_succ i.val r
        have hchR : (Nat.choose (i.val + 1) j.val : R) =
            (Nat.choose i.val (j.val - 1) : R) + (Nat.choose i.val j.val : R) := by
          rw [hch, Nat.cast_add]
        have he1 : i.val + 1 - j.val = i.val - (j.val - 1) := by omega
        have he2 : i.val + 1 - j.val = (i.val - j.val) + 1 := by omega
        rw [hchR, add_mul, ← he1, he2, pow_succ']
        ring
      · by_cases heq : j.val = i.val + 1
        · have hj1 : j.val - 1 ≤ i.val := by omega
          have hle1 : j.val ≤ i.val + 1 := le_of_eq heq
          simp only [hle1, hj1, hji, ↓reduceIte, mul_zero, add_zero]
          have hsub1 : i.val + 1 - j.val = 0 := by omega
          have hsub2 : i.val - (j.val - 1) = 0 := by omega
          rw [hsub1, hsub2, heq, Nat.add_sub_cancel]
          simp
        · have hnot1 : ¬ j.val ≤ i.val + 1 := by omega
          have hnot2 : ¬ j.val - 1 ≤ i.val := by omega
          simp only [hnot1, hnot2, hji, ↓reduceIte]
          ring
    · have hj0 : j.val = 0 := by omega
      simp only [hj, ↓reduceDIte, zero_add, pascalGauge_apply]
      rw [hj0]
      simp [pow_succ']
  · have hi_lt : i.val < m + 1 := i.isLt
    have hi_eq : i = Fin.last m := Fin.ext (by dsimp only [Fin.val_last]; omega)
    subst hi_eq
    rw [Pi.single_eq_same, one_mul]
    have hlhs :
        (∑ k : Fin (m + 1), jordanShift (m + 1) (Fin.last m) k * pascalGauge (m + 1) z k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := k.isLt
      have hne : m + 1 ≠ k.val := by omega
      simp [jordanShift, Fin.last, hne]
    rw [hlhs]
    symm
    rw [sub_eq_zero]
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte, pascalGauge_apply]
      simp only [Fin.val_last]
      have hjm : j.val ≤ m := Nat.le_of_lt_succ j.isLt
      have hj1m : j.val - 1 ≤ m := by omega
      simp only [hj1m, hjm, ↓reduceIte]
      have hch : Nat.choose (m + 1) j.val = Nat.choose m (j.val - 1) + Nat.choose m j.val := by
        cases hj_val : j.val with
        | zero => omega
        | succ r => simpa [Nat.succ_sub_one] using Nat.choose_succ_succ m r
      have hchR : (Nat.choose (m + 1) j.val : R) =
          (Nat.choose m (j.val - 1) : R) + (Nat.choose m j.val : R) := by
        rw [hch, Nat.cast_add]
      have he1 : m - (j.val - 1) = m + 1 - j.val := by omega
      have he2 : m + 1 - j.val = (m - j.val) + 1 := by omega
      rw [he1, hchR, add_mul, he2, pow_succ']
      ring
    · have hj0 : j.val = 0 := by omega
      simp [pascalGauge_apply, hj0, Fin.last, pow_succ']

theorem companion_exponential_gauge_conjugation {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z =
      jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) +
        gaugeDefect a z := by
  have h1 :
      companionMatrix a * pascalGauge (m + 1) z =
        pascalGauge (m + 1) z *
          (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) +
          gaugeDefect a z := by
    rw [companionMatrix, Matrix.add_mul, jordanShift_mul_pascalGauge]
    have hv :
        Matrix.vecMulVec (Pi.single (Fin.last m) (1 : R)) a * pascalGauge (m + 1) z -
          Matrix.vecMulVec (Pi.single (Fin.last m) 1)
            (fun j => (Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)) =
          gaugeDefect a z := by
      ext i j
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          gaugeDefect, Matrix.vecMulVec_apply, gaugeResidual]
      by_cases hi : i = Fin.last m
      · subst hi
        simp only [Pi.single_eq_same, one_mul, Matrix.vecMulVec_apply, pascalGauge_apply]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
      · simp [Pi.single_eq_of_ne hi, Matrix.vecMulVec_apply]
    calc
      pascalGauge (m + 1) z *
            (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) -
          Matrix.vecMulVec (Pi.single (Fin.last m) 1)
            (fun j => (Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)) +
          Matrix.vecMulVec (Pi.single (Fin.last m) 1) a * pascalGauge (m + 1) z
        = pascalGauge (m + 1) z *
            (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) +
            (Matrix.vecMulVec (Pi.single (Fin.last m) 1) a * pascalGauge (m + 1) z -
              Matrix.vecMulVec (Pi.single (Fin.last m) 1)
                (fun j => (Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val))) := by
            abel
      _ = _ := by rw [hv]
  have h2 : pascalGauge (m + 1) (-z) * gaugeDefect a z = gaugeDefect a z := by
    ext i j
    rw [Matrix.mul_apply, gaugeDefect, Matrix.vecMulVec_apply]
    have hmul :
        (∑ k : Fin (m + 1),
          pascalGauge (m + 1) (-z) i k *
            Matrix.vecMulVec (Pi.single (Fin.last m) (1 : R)) (gaugeResidual a z) k j) =
          Matrix.mulVec (pascalGauge (m + 1) (-z)) (Pi.single (Fin.last m) 1) i *
            gaugeResidual a z j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.vecMulVec_apply, mul_assoc]
    rw [hmul, pascalGauge_mulVec_last]
  calc
    pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z
      = pascalGauge (m + 1) (-z) * (companionMatrix a * pascalGauge (m + 1) z) := by
          rw [Matrix.mul_assoc]
    _ = pascalGauge (m + 1) (-z) *
          (pascalGauge (m + 1) z *
            (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) +
            gaugeDefect a z) := by rw [h1]
    _ = (pascalGauge (m + 1) (-z) * pascalGauge (m + 1) z) *
          (jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) +
          pascalGauge (m + 1) (-z) * gaugeDefect a z := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
    _ = jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) +
          gaugeDefect a z := by
          rw [pascalGauge_neg_mul, Matrix.one_mul, h2]

theorem gaugeResidual_zero_eq_neg_eval {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    gaugeResidual a z ⟨0, Nat.zero_lt_succ m⟩ = -(companionPoly a).eval z := by
  rw [gaugeResidual, companionPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  have hsum :
      (∑ k : Fin (m + 1), Polynomial.C (a k) * Polynomial.X ^ k.val).eval z =
        ∑ k : Fin (m + 1), a k * z ^ k.val := by
    change Polynomial.evalRingHom z (∑ k : Fin (m + 1), Polynomial.C (a k) * Polynomial.X ^ k.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.evalRingHom]
  rw [hsum]
  simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
  ring

theorem companionPoly_taylor_shift {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    (companionPoly a).comp (Polynomial.X + Polynomial.C z) =
      Polynomial.X ^ (m + 1) -
        ∑ j : Fin (m + 1), Polynomial.C (gaugeResidual a z j) * Polynomial.X ^ j.val := by
  rw [companionPoly, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sum_comp]
  have hpow :
      (Polynomial.X + Polynomial.C z) ^ (m + 1) =
        Polynomial.X ^ (m + 1) +
          ∑ j : Fin (m + 1),
            Polynomial.C ((Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)) * Polynomial.X ^ j.val := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
    rw [add_comm, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_natCast]
    ring
  have hsum :
      (∑ k : Fin (m + 1), (Polynomial.C (a k) * Polynomial.X ^ k.val).comp (Polynomial.X + Polynomial.C z)) =
        ∑ j : Fin (m + 1),
          Polynomial.C (∑ k : Fin (m + 1),
            if j.val ≤ k.val then a k * ((Nat.choose k.val j.val : R) * z ^ (k.val - j.val)) else 0) *
            Polynomial.X ^ j.val := by
    have hinner :
        ∀ k : Fin (m + 1),
          (Polynomial.C (a k) * Polynomial.X ^ k.val).comp (Polynomial.X + Polynomial.C z) =
            ∑ j : Fin (m + 1),
              Polynomial.C (if j.val ≤ k.val then a k * ((Nat.choose k.val j.val : R) * z ^ (k.val - j.val)) else 0) *
                Polynomial.X ^ j.val := by
      intro k
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          add_pow, Finset.mul_sum]
      have hrange :
          (∑ j : Fin (m + 1),
            Polynomial.C (if j.val ≤ k.val then a k * ((Nat.choose k.val j.val : R) * z ^ (k.val - j.val)) else 0) *
              Polynomial.X ^ j.val) =
            ∑ j ∈ Finset.range (m + 1),
              Polynomial.C (if j ≤ k.val then a k * ((Nat.choose k.val j : R) * z ^ (k.val - j)) else 0) *
                Polynomial.X ^ j :=
        Fin.sum_univ_eq_sum_range
          (fun j => Polynomial.C (if j ≤ k.val then a k * ((Nat.choose k.val j : R) * z ^ (k.val - j)) else 0) *
            Polynomial.X ^ j) (m + 1)
      rw [hrange]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.isLt))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp only [hle, ↓reduceIte, map_mul, map_natCast, map_pow]
        ring
      · intro j _ hj
        have hnot : ¬ j ≤ k.val := by
          intro hle
          exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [hnot]
    rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_mul]
  rw [hpow, hsum]
  have hres :
      (∑ j : Fin (m + 1), Polynomial.C (gaugeResidual a z j) * Polynomial.X ^ j.val) =
        (∑ j : Fin (m + 1),
          Polynomial.C (∑ k : Fin (m + 1),
            if j.val ≤ k.val then a k * ((Nat.choose k.val j.val : R) * z ^ (k.val - j.val)) else 0) *
            Polynomial.X ^ j.val) -
        (∑ j : Fin (m + 1),
          Polynomial.C ((Nat.choose (m + 1) j.val : R) * z ^ (m + 1 - j.val)) * Polynomial.X ^ j.val) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gaugeResidual, map_sub, sub_mul]
  rw [hres]
  abel

theorem companion_exact_jordan_of_power_poly {m : ℕ} (a : Fin (m + 1) → R) (z : R)
    (hpow : (companionPoly a).comp (Polynomial.X + Polynomial.C z) = Polynomial.X ^ (m + 1)) :
    pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z =
      jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) := by
  have hzero : gaugeResidual a z = 0 := by
    have hshift := companionPoly_taylor_shift a z
    rw [hpow] at hshift
    have hsum0 : (∑ j : Fin (m + 1), Polynomial.C (gaugeResidual a z j) * Polynomial.X ^ j.val) = 0 := by
      have h1 : Polynomial.X ^ (m + 1) -
          (Polynomial.X ^ (m + 1) -
            ∑ j : Fin (m + 1), Polynomial.C (gaugeResidual a z j) * Polynomial.X ^ j.val) = 0 := by
        rw [← hshift, sub_self]
      simpa using h1
    ext j
    have hc : (Polynomial.lcoeff R j.val)
        (∑ k : Fin (m + 1), Polynomial.C (gaugeResidual a z k) * Polynomial.X ^ k.val) = 0 := by
      rw [hsum0, map_zero]
    rw [map_sum] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] using hc
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [companion_exponential_gauge_conjugation, gaugeDefect, hzero]
  have hdef : Matrix.vecMulVec (Pi.single (Fin.last m) (1 : R)) (0 : Fin (m + 1) → R) = 0 := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hdef, add_zero]

theorem gaugeDefect_mulVec {m : ℕ} (a : Fin (m + 1) → R) (z : R) (v : Fin (m + 1) → R)
    (i : Fin (m + 1)) :
    Matrix.mulVec (gaugeDefect a z) v i =
      if i = Fin.last m then ∑ j : Fin (m + 1), gaugeResidual a z j * v j else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i = Fin.last m
  · subst hi
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [gaugeDefect, Matrix.vecMulVec_apply]
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [gaugeDefect, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi]

theorem companion_gauge_det_invariant {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    (pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z).det =
      (companionMatrix a).det := by
  rw [Matrix.det_mul, Matrix.det_mul, pascalGauge_det, pascalGauge_det, one_mul, mul_one]

theorem companion_gauge_trace_invariant {m : ℕ} (a : Fin (m + 1) → R) (z : R) :
    (pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z).trace =
      (companionMatrix a).trace := by
  rw [Matrix.trace_mul_cycle, pascalGauge_mul_neg, Matrix.one_mul]

end CommRing

section StrongRank

variable {K : Type*} [CommRing K] [StrongRankCondition K]

theorem gaugeDefect_rank_le_one {m : ℕ} (a : Fin (m + 1) → K) (z : K) :
    (gaugeDefect a z).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (Pi.single (Fin.last m) (1 : K)) (gaugeResidual a z)

theorem companion_exponential_gauge_synthesis {m : ℕ} (a : Fin (m + 1) → K) (z w : K) :
    (pascalGauge (m + 1) z * pascalGauge (m + 1) w = pascalGauge (m + 1) (z + w)) ∧
    ((pascalGauge (m + 1) z).det = 1) ∧
    (pascalGauge (m + 1) (-z) * companionMatrix a * pascalGauge (m + 1) z =
      jordanShift (m + 1) + z • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) +
        gaugeDefect a z) ∧
    (gaugeResidual a z 0 = -(companionPoly a).eval z) ∧
    ((companionPoly a).comp (Polynomial.X + Polynomial.C z) =
      Polynomial.X ^ (m + 1) -
        ∑ j : Fin (m + 1), Polynomial.C (gaugeResidual a z j) * Polynomial.X ^ j.val) ∧
    ((gaugeDefect a z).rank ≤ 1) :=
  ⟨pascalGauge_mul (m + 1) z w,
   pascalGauge_det (m + 1) z,
   companion_exponential_gauge_conjugation a z,
   gaugeResidual_zero_eq_neg_eval a z,
   companionPoly_taylor_shift a z,
   gaugeDefect_rank_le_one a z⟩

end StrongRank

assert_pure_kernel pascalGauge_zero
assert_pure_kernel pascalGauge_mul
assert_pure_kernel pascalGauge_det
assert_pure_kernel jordanShift_mul_pascalGauge
assert_pure_kernel companion_exponential_gauge_conjugation
assert_pure_kernel gaugeResidual_zero_eq_neg_eval
assert_pure_kernel companionPoly_taylor_shift
assert_pure_kernel companion_exact_jordan_of_power_poly
assert_pure_kernel gaugeDefect_mulVec
assert_pure_kernel companion_gauge_det_invariant
assert_pure_kernel companion_gauge_trace_invariant
assert_pure_kernel gaugeDefect_rank_le_one
assert_pure_kernel companion_exponential_gauge_synthesis

end PhysProof.Analysis.Matrix.CompanionExponentialGauge
