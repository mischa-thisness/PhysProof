import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry

/-! Computable Reals — Real numbers as programs producing ℚ approximations with certified Cauchy rate — the foundational type for computable physics. -/

namespace PhysProof

structure ComputableReal where
  approx : ℕ → ℚ
  cauchy_rate : ∀ (m n : ℕ),
    |approx m - approx n| ≤ (1 : ℚ) / (↑(min m n) + 1)

def computableZero : ComputableReal where
  approx := fun _ => 0
  cauchy_rate := fun _ _ => by simp only [sub_self, abs_zero]; positivity

def computableOne : ComputableReal where
  approx := fun _ => 1
  cauchy_rate := fun _ _ => by simp only [sub_self, abs_zero]; positivity

def computableFromRat (q : ℚ) : ComputableReal where
  approx := fun _ => q
  cauchy_rate := fun _ _ => by simp only [sub_self, abs_zero]; positivity

def ComputableReal.add (x y : ComputableReal) : ComputableReal where
  approx := fun n => x.approx (2 * n + 1) + y.approx (2 * n + 1)
  cauchy_rate := by
    intro m n
    have hrw : x.approx (2 * m + 1) + y.approx (2 * m + 1) -
               (x.approx (2 * n + 1) + y.approx (2 * n + 1)) =
               (x.approx (2 * m + 1) - x.approx (2 * n + 1)) +
               (y.approx (2 * m + 1) - y.approx (2 * n + 1)) := by ring
    rw [hrw]
    have htri := abs_add_le (x.approx (2 * m + 1) - x.approx (2 * n + 1))
                            (y.approx (2 * m + 1) - y.approx (2 * n + 1))
    have hx := x.cauchy_rate (2 * m + 1) (2 * n + 1)
    have hy := y.cauchy_rate (2 * m + 1) (2 * n + 1)
    have hmin : min (2 * m + 1) (2 * n + 1) = 2 * min m n + 1 := by omega
    rw [hmin] at hx hy
    calc |_ + _|
        ≤ |x.approx (2 * m + 1) - x.approx (2 * n + 1)| +
          |y.approx (2 * m + 1) - y.approx (2 * n + 1)| := htri
      _ ≤ 1 / (↑(2 * min m n + 1) + 1) + 1 / (↑(2 * min m n + 1) + 1) := by linarith
      _ = 1 / (↑(min m n) + 1) := by
            push_cast
            have hpos : (0 : ℚ) < ↑(min m n) + 1 := by positivity
            field_simp
            ring

def ComputableReal.neg (x : ComputableReal) : ComputableReal where
  approx := fun n => -(x.approx n)
  cauchy_rate := by
    intro m n
    show |-(x.approx m) - -(x.approx n)| ≤ _
    rw [show -(x.approx m) - -(x.approx n) = -(x.approx m - x.approx n) from by ring,
        abs_neg]
    exact x.cauchy_rate m n

def ComputableReal.sub (x y : ComputableReal) : ComputableReal :=
  x.add y.neg

theorem ComputableReal.approx_bound (x : ComputableReal) (n : ℕ) :
    |x.approx n| ≤ |x.approx 0| + 1 := by
  have h := x.cauchy_rate n 0
  simp only [Nat.min_zero] at h
  have h1 : |x.approx n| = |x.approx 0 + (x.approx n - x.approx 0)| := by ring_nf
  rw [h1]
  calc |x.approx 0 + (x.approx n - x.approx 0)|
      ≤ |x.approx 0| + |x.approx n - x.approx 0| := abs_add_le _ _
    _ ≤ |x.approx 0| + 1 := by linarith

def ComputableReal.mul (x y : ComputableReal) : ComputableReal where
  approx := fun n =>
    let B := max (|x.approx 0|) (|y.approx 0|) + 2
    let k := (2 * B * (↑n + 1)).ceil.toNat
    x.approx k * y.approx k
  cauchy_rate := by
    intro m n
    simp only []
    set B := max (|x.approx 0|) (|y.approx 0|) + 2 with hB_def
    set k_m := (2 * B * (↑m + 1)).ceil.toNat with hk_m_def
    set k_n := (2 * B * (↑n + 1)).ceil.toNat with hk_n_def
    have hB_pos : (0 : ℚ) < B := by
      simp only [hB_def]
      linarith [le_max_left (|x.approx 0|) (|y.approx 0|), abs_nonneg (x.approx 0)]
    have hrw : x.approx k_m * y.approx k_m - x.approx k_n * y.approx k_n =
               x.approx k_m * (y.approx k_m - y.approx k_n) +
               y.approx k_n * (x.approx k_m - x.approx k_n) := by ring
    rw [hrw]
    have hxb : ∀ k, |x.approx k| ≤ B - 1 := fun k => by
      have h1 := x.approx_bound k; simp only [hB_def]
      linarith [le_max_left (|x.approx 0|) (|y.approx 0|)]
    have hyb : ∀ k, |y.approx k| ≤ B - 1 := fun k => by
      have h1 := y.approx_bound k; simp only [hB_def]
      linarith [le_max_right (|x.approx 0|) (|y.approx 0|)]
    have hBm_pos : (0 : ℚ) < 2 * B * (↑m + 1) := by positivity
    have hBn_pos : (0 : ℚ) < 2 * B * (↑n + 1) := by positivity
    have le_ceil_toNat : ∀ (a : ℚ), 0 < a → a ≤ ↑(a.ceil.toNat) := by
      intro a ha
      have hle : a ≤ a.ceil := Rat.le_ceil
      have hnn : (0 : ℤ) ≤ a.ceil := by
        have h0a : (0 : ℚ) ≤ a := le_of_lt ha
        have h0c : (0 : ℚ) ≤ (a.ceil : ℚ) := le_trans h0a hle
        exact_mod_cast h0c
      calc a ≤ ↑(a.ceil) := hle
        _ = ↑((a.ceil.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hnn]
        _ = ↑(a.ceil.toNat) := by push_cast; ring
    have hceil_m : 2 * B * (↑m + 1) ≤ (k_m : ℚ) := le_ceil_toNat _ hBm_pos
    have hceil_n : 2 * B * (↑n + 1) ≤ (k_n : ℚ) := le_ceil_toNat _ hBn_pos
    have hmin_k : 2 * B * (↑(min m n) + 1) ≤ (↑(min k_m k_n) : ℚ) := by
      push_cast [Nat.cast_min]
      calc 2 * B * (min (↑m : ℚ) ↑n + 1)
          = min (2 * B * (↑m + 1)) (2 * B * (↑n + 1)) := by
            rw [show min (↑m : ℚ) ↑n + 1 = min (↑m + 1) (↑n + 1) from by
              simp [min_add_add_right]]
            rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℚ) ≤ 2 * B)]
        _ ≤ min (↑k_m : ℚ) ↑k_n := min_le_min hceil_m hceil_n
    have hmin_pos : (0 : ℚ) < ↑(min k_m k_n) + 1 := by positivity
    have hx_diff := x.cauchy_rate k_m k_n
    have hy_diff := y.cauchy_rate k_m k_n
    have htri := abs_add_le (x.approx k_m * (y.approx k_m - y.approx k_n))
                            (y.approx k_n * (x.approx k_m - x.approx k_n))
    have hterm1 : |x.approx k_m * (y.approx k_m - y.approx k_n)|
        ≤ (B - 1) * (1 / (↑(min k_m k_n) + 1)) := by
      rw [abs_mul]
      exact mul_le_mul (hxb k_m) hy_diff (abs_nonneg _)
        (by linarith [hxb k_m, abs_nonneg (x.approx k_m)])
    have hterm2 : |y.approx k_n * (x.approx k_m - x.approx k_n)|
        ≤ (B - 1) * (1 / (↑(min k_m k_n) + 1)) := by
      rw [abs_mul]
      exact mul_le_mul (hyb k_n) hx_diff (abs_nonneg _)
        (by linarith [hyb k_n, abs_nonneg (y.approx k_n)])
    have hmin_mn_pos : (0 : ℚ) < ↑(min m n) + 1 := by positivity
    calc |x.approx k_m * (y.approx k_m - y.approx k_n) +
          y.approx k_n * (x.approx k_m - x.approx k_n)|
        ≤ |x.approx k_m * (y.approx k_m - y.approx k_n)| +
          |y.approx k_n * (x.approx k_m - x.approx k_n)| := htri
      _ ≤ (B - 1) * (1 / (↑(min k_m k_n) + 1)) +
          (B - 1) * (1 / (↑(min k_m k_n) + 1)) := by linarith
      _ = 2 * (B - 1) / (↑(min k_m k_n) + 1) := by ring
      _ ≤ 2 * B / (↑(min k_m k_n) + 1) := by
            apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hmin_pos)
      _ ≤ 2 * B / (2 * B * (↑(min m n) + 1)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            linarith
      _ = 1 / (↑(min m n) + 1) := by
            have hB2 : (2 * B : ℚ) ≠ 0 := by positivity
            rw [div_mul_eq_div_div, div_self hB2, one_div]

instance : Add ComputableReal := ⟨ComputableReal.add⟩
instance : Neg ComputableReal := ⟨ComputableReal.neg⟩
instance : Sub ComputableReal := ⟨ComputableReal.sub⟩
instance : Mul ComputableReal := ⟨ComputableReal.mul⟩
instance : Zero ComputableReal := ⟨computableZero⟩
instance : One ComputableReal := ⟨computableOne⟩

noncomputable def ComputableReal.toReal (x : ComputableReal) : ℝ :=
  Real.mk ⟨x.approx, fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun j hj => ?_⟩
    have hcr := x.cauchy_rate j N
    rw [min_eq_right hj] at hcr
    calc |x.approx j - x.approx N|
        ≤ 1 / (↑N + 1) := hcr
      _ < ε := by
          have hN1 : (0 : ℚ) < ↑N + 1 := by positivity
          rw [div_lt_comm₀ hN1 hε]
          linarith⟩

theorem ComputableReal.error_bound (x : ComputableReal) (n : ℕ) :
    |x.toReal - (x.approx n : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  change |Real.mk ⟨x.approx, _⟩ - ↑(x.approx n)| ≤ _
  apply Real.mk_near_of_forall_near
  refine ⟨n, fun j hj => ?_⟩
  change |(x.approx j : ℝ) - (x.approx n : ℝ)| ≤ 1 / ((n : ℝ) + 1)
  have hcr := x.cauchy_rate j n
  rw [min_eq_right hj] at hcr
  have h1 : (↑(x.approx j) : ℝ) - ↑(x.approx n) = ↑(x.approx j - x.approx n) := by push_cast; ring
  have h2 : |(↑(x.approx j - x.approx n) : ℝ)| = ↑|x.approx j - x.approx n| := by
    exact_mod_cast Rat.cast_abs (x.approx j - x.approx n)
  have h3 : (1 : ℝ) / ((n : ℝ) + 1) = ↑((1 : ℚ) / (↑n + 1)) := by push_cast; ring
  rw [h1, h2, h3]
  exact_mod_cast hcr

theorem ComputableReal.toReal_add (x y : ComputableReal) :
    (x.add y).toReal = x.toReal + y.toReal := by
  unfold ComputableReal.toReal ComputableReal.add
  simp only
  erw [← Real.mk_add]
  erw [Real.mk_eq]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun j hj => ?_⟩
  change |x.approx (2 * j + 1) + y.approx (2 * j + 1) -
       (x.approx j + y.approx j)| < ε
  have hrw : (x.approx (2 * j + 1) + y.approx (2 * j + 1)) -
             (x.approx j + y.approx j) =
             (x.approx (2 * j + 1) - x.approx j) +
             (y.approx (2 * j + 1) - y.approx j) := by ring
  rw [hrw]
  have htri := abs_add_le (x.approx (2 * j + 1) - x.approx j)
                          (y.approx (2 * j + 1) - y.approx j)
  have hx := x.cauchy_rate (2 * j + 1) j
  have hy := y.cauchy_rate (2 * j + 1) j
  have hmin : min (2 * j + 1) j = j := by omega
  rw [hmin] at hx hy
  calc |_ + _|
      ≤ |x.approx (2 * j + 1) - x.approx j| +
        |y.approx (2 * j + 1) - y.approx j| := htri
    _ ≤ 1 / (↑j + 1) + 1 / (↑j + 1) := by linarith
    _ = 2 / (↑j + 1) := by ring
    _ < ε := by
        have hj1 : (0 : ℚ) < ↑j + 1 := by positivity
        rw [div_lt_comm₀ hj1 hε]
        calc 2 / ε < ↑N := hN
          _ ≤ ↑j := by exact_mod_cast hj
          _ < ↑j + 1 := by linarith

theorem ComputableReal.toReal_neg (x : ComputableReal) :
    x.neg.toReal = -x.toReal := by
  unfold ComputableReal.toReal ComputableReal.neg
  simp only
  erw [← Real.mk_neg]
  congr 1

theorem ComputableReal.toReal_fromRat (q : ℚ) :
    (computableFromRat q).toReal = (q : ℝ) := by
  unfold ComputableReal.toReal computableFromRat
  exact Real.mk_const

theorem ComputableReal.toReal_zero :
    computableZero.toReal = 0 := by
  have : computableZero = computableFromRat 0 := by rfl
  rw [this, toReal_fromRat]
  simp

def ComputableReal.isEventuallyPositive (x : ComputableReal) : Prop :=
  ∃ n : ℕ, x.approx n - 1 / (↑n + 1) > 0

theorem ComputableReal.toReal_pos_of_eventually_positive (x : ComputableReal)
    (h : x.isEventuallyPositive) : 0 < x.toReal := by
  obtain ⟨n, hn⟩ := h
  have heb := x.error_bound n
  have hlb : (x.approx n : ℝ) - 1 / ((n : ℝ) + 1) ≤ x.toReal := by
    linarith [neg_abs_le (x.toReal - (x.approx n : ℝ))]
  have hpos : (0 : ℝ) < (x.approx n : ℝ) - 1 / ((n : ℝ) + 1) := by
    have hq : (0 : ℚ) < x.approx n - 1 / (↑n + 1) := hn
    have hcast : ((x.approx n - 1 / (↑n + 1) : ℚ) : ℝ) =
        (x.approx n : ℝ) - 1 / ((n : ℝ) + 1) := by push_cast; ring
    rw [← hcast]; exact_mod_cast hq
  linarith

end PhysProof

namespace PhysProof
assert_no_sorry ComputableReal.error_bound
assert_no_sorry ComputableReal.toReal_fromRat
assert_no_sorry ComputableReal.toReal_neg
assert_no_sorry ComputableReal.toReal_zero
assert_no_sorry ComputableReal.toReal_add
assert_no_sorry ComputableReal.toReal_pos_of_eventually_positive
end PhysProof
