import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-! Edmonds Spin-1/2 Limit of the 6j Symbol — Racah-sum 6j, labels 2j, one spin 1/2: closed forms; ± √((2b+1)(2c+1)) times it tends to cos(θ/2), sin(θ/2) when one triangle is scaled up. Not the Ponzano–Regge or 4D Regge asymptotics. -/

noncomputable section

namespace PhysProof.Pregeometry.EdmondsLimit

open Filter Topology

def Triad (a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ (a + b + c) % 2 = 0

instance (a b c : ℕ) : Decidable (Triad a b c) :=
  inferInstanceAs (Decidable (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ (a + b + c) % 2 = 0))

def triangleCoeff (a b c : ℕ) : ℝ :=
  √((((a + b - c) / 2).factorial : ℝ) * (((a + c - b) / 2).factorial : ℝ) *
    (((b + c - a) / 2).factorial : ℝ) / (((a + b + c) / 2 + 1).factorial : ℝ))

def racahTerm (a b c d e f t : ℕ) : ℝ :=
  (-1 : ℝ) ^ t * ((t + 1).factorial : ℝ) /
    (((t - (a + b + c) / 2).factorial : ℝ) * ((t - (a + e + f) / 2).factorial : ℝ) *
      ((t - (d + b + f) / 2).factorial : ℝ) * ((t - (d + e + c) / 2).factorial : ℝ) *
      (((a + b + d + e) / 2 - t).factorial : ℝ) * (((b + c + e + f) / 2 - t).factorial : ℝ) *
      (((a + c + d + f) / 2 - t).factorial : ℝ))

def racahSum (a b c d e f : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc
      (max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2)))
      (min ((a + b + d + e) / 2) (min ((b + c + e + f) / 2) ((a + c + d + f) / 2))),
    racahTerm a b c d e f t

def sixJ (a b c d e f : ℕ) : ℝ :=
  if Triad a b c ∧ Triad a e f ∧ Triad d b f ∧ Triad d e c then
    triangleCoeff a b c * triangleCoeff a e f * triangleCoeff d b f * triangleCoeff d e c *
      racahSum a b c d e f
  else 0

theorem triangleCoeff_param (x y z : ℕ) :
    triangleCoeff (x + y) (x + z) (y + z) =
      √((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ) /
        ((x + y + z + 1).factorial : ℝ)) := by
  have h1 : (x + y + (x + z) - (y + z)) / 2 = x := by omega
  have h2 : (x + y + (y + z) - (x + z)) / 2 = y := by omega
  have h3 : (x + z + (y + z) - (x + y)) / 2 = z := by omega
  have h4 : (x + y + (x + z) + (y + z)) / 2 + 1 = x + y + z + 1 := by omega
  unfold triangleCoeff
  rw [h1, h2, h3, h4]

theorem factorial_ratio (n : ℕ) :
    (n.factorial : ℝ) / ((n + 2).factorial : ℝ) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    ring
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [h]
  field_simp

theorem triangleCoeff_half_up (n : ℕ) :
    triangleCoeff 1 n (n + 1) = √(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have h := triangleCoeff_param 0 1 n
  have e1 : 0 + 1 = 1 := rfl
  have e2 : 0 + n = n := by omega
  have e3 : 1 + n = n + 1 := by omega
  have e4 : n + 1 + 1 = n + 2 := rfl
  rw [e1, e2, e3, e4] at h
  rw [h, ← factorial_ratio]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]

theorem triangleCoeff_half_down (n : ℕ) :
    triangleCoeff 1 (n + 1) n = √(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have h := triangleCoeff_param 1 0 n
  have e1 : 1 + 0 = 1 := rfl
  have e2 : 0 + n = n := by omega
  have e3 : 1 + n = n + 1 := by omega
  have e4 : n + 1 + 1 = n + 2 := rfl
  rw [e1, e2, e3, e4] at h
  rw [h, ← factorial_ratio]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]

theorem racahSum_lower (x y z : ℕ) :
    racahSum (x + y) (x + (z + 1)) (y + (z + 1)) 1 (y + z) (x + z) =
      (-1 : ℝ) ^ (x + y + z + 1) * (((x + y + z + 2).factorial : ℝ) /
        ((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ))) := by
  have s1 : (x + y + (x + (z + 1)) + (y + (z + 1))) / 2 = x + y + z + 1 := by omega
  have s2 : (x + y + (y + z) + (x + z)) / 2 = x + y + z := by omega
  have s3 : (1 + (x + (z + 1)) + (x + z)) / 2 = x + z + 1 := by omega
  have s4 : (1 + (y + z) + (y + (z + 1))) / 2 = y + z + 1 := by omega
  have p1 : (x + y + (x + (z + 1)) + 1 + (y + z)) / 2 = x + y + z + 1 := by omega
  have p2 : (x + (z + 1) + (y + (z + 1)) + (y + z) + (x + z)) / 2 = x + y + z + 1 + z := by
    omega
  have p3 : (x + y + (y + (z + 1)) + 1 + (x + z)) / 2 = x + y + z + 1 := by omega
  have lo : max (max (x + y + z + 1) (x + y + z)) (max (x + z + 1) (y + z + 1)) =
      x + y + z + 1 := by omega
  have hi : min (x + y + z + 1) (min (x + y + z + 1 + z) (x + y + z + 1)) = x + y + z + 1 := by
    omega
  have d0 : x + y + z + 1 - (x + y + z + 1) = 0 := by omega
  have d1 : x + y + z + 1 - (x + y + z) = 1 := by omega
  have d2 : x + y + z + 1 - (x + z + 1) = y := by omega
  have d3 : x + y + z + 1 - (y + z + 1) = x := by omega
  have d4 : x + y + z + 1 + z - (x + y + z + 1) = z := by omega
  have d5 : x + y + z + 1 + 1 = x + y + z + 2 := by omega
  unfold racahSum racahTerm
  rw [s1, s2, s3, s4, p1, p2, p3, lo, hi, Finset.Icc_self, Finset.sum_singleton,
    d0, d1, d2, d3, d4, d5]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_one]
  rw [mul_div_assoc, mul_comm (y.factorial : ℝ) (x.factorial : ℝ)]

theorem racahSum_upper (x y z : ℕ) :
    racahSum (x + (y + 1)) (x + z) (y + 1 + z) 1 (y + z) (x + z + 1) =
      (-1 : ℝ) ^ (x + y + z + 1) * (((x + y + z + 2).factorial : ℝ) /
        ((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ))) := by
  have s1 : (x + (y + 1) + (x + z) + (y + 1 + z)) / 2 = x + y + z + 1 := by omega
  have s2 : (x + (y + 1) + (y + z) + (x + z + 1)) / 2 = x + y + z + 1 := by omega
  have s3 : (1 + (x + z) + (x + z + 1)) / 2 = x + z + 1 := by omega
  have s4 : (1 + (y + z) + (y + 1 + z)) / 2 = y + z + 1 := by omega
  have p1 : (x + (y + 1) + (x + z) + 1 + (y + z)) / 2 = x + y + z + 1 := by omega
  have p2 : (x + z + (y + 1 + z) + (y + z) + (x + z + 1)) / 2 = x + y + z + 1 + z := by
    omega
  have p3 : (x + (y + 1) + (y + 1 + z) + 1 + (x + z + 1)) / 2 = x + y + z + 1 + 1 := by omega
  have lo : max (max (x + y + z + 1) (x + y + z + 1)) (max (x + z + 1) (y + z + 1)) =
      x + y + z + 1 := by omega
  have hi : min (x + y + z + 1) (min (x + y + z + 1 + z) (x + y + z + 1 + 1)) =
      x + y + z + 1 := by omega
  have d0 : x + y + z + 1 - (x + y + z + 1) = 0 := by omega
  have d1 : x + y + z + 1 + 1 - (x + y + z + 1) = 1 := by omega
  have d2 : x + y + z + 1 - (x + z + 1) = y := by omega
  have d3 : x + y + z + 1 - (y + z + 1) = x := by omega
  have d4 : x + y + z + 1 + z - (x + y + z + 1) = z := by omega
  have d5 : x + y + z + 1 + 1 = x + y + z + 2 := by omega
  unfold racahSum racahTerm
  rw [s1, s2, s3, s4, p1, p2, p3, lo, hi, Finset.Icc_self, Finset.sum_singleton,
    d0, d1, d2, d3, d4, d5]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_one]
  rw [mul_div_assoc, mul_comm (y.factorial : ℝ) (x.factorial : ℝ)]

theorem sqrt_four_mul (A B C D T R s : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (h : A * B * C * D * T ^ 2 = R) :
    √A * √B * √C * √D * (s * T) = s * √R := by
  have hAB : 0 ≤ A * B := mul_nonneg hA hB
  have hABC : 0 ≤ A * B * C := mul_nonneg hAB hC
  have hABCD : 0 ≤ A * B * C * D := mul_nonneg hABC hD
  rw [← h, Real.sqrt_mul hABCD, Real.sqrt_mul hABC, Real.sqrt_mul hAB, Real.sqrt_mul hA,
    Real.sqrt_sq hT]
  ring

theorem factorial_step (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem sixJ_lower_param (x y z : ℕ) :
    sixJ (x + y) (x + (z + 1)) (y + (z + 1)) 1 (y + z) (x + z) =
      (-1 : ℝ) ^ (x + y + z + 1) *
        √(((x : ℝ) + y + z + 2) * ((z : ℝ) + 1) /
          (((x : ℝ) + z + 1) * ((x : ℝ) + z + 2) * (((y : ℝ) + z + 1) * ((y : ℝ) + z + 2)))) := by
  have hadm : Triad (x + y) (x + (z + 1)) (y + (z + 1)) ∧ Triad (x + y) (y + z) (x + z) ∧
      Triad 1 (x + (z + 1)) (x + z) ∧ Triad 1 (y + z) (y + (z + 1)) := by
    unfold Triad
    omega
  have t2 : triangleCoeff (x + y) (y + z) (x + z) =
      √((y.factorial : ℝ) * (x.factorial : ℝ) * (z.factorial : ℝ) /
        ((y + x + z + 1).factorial : ℝ)) := by
    rw [Nat.add_comm x y]
    exact triangleCoeff_param y x z
  have t3 : triangleCoeff 1 (x + (z + 1)) (x + z) =
      √(1 / ((((x + z : ℕ) : ℝ) + 1) * (((x + z : ℕ) : ℝ) + 2))) :=
    triangleCoeff_half_down (x + z)
  have t4 : triangleCoeff 1 (y + z) (y + (z + 1)) =
      √(1 / ((((y + z : ℕ) : ℝ) + 1) * (((y + z : ℕ) : ℝ) + 2))) :=
    triangleCoeff_half_up (y + z)
  unfold sixJ
  rw [ite_eq_left hadm, triangleCoeff_param x y (z + 1), t2, t3, t4, racahSum_lower]
  apply sqrt_four_mul
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · have e1 : x + y + (z + 1) + 1 = x + y + z + 1 + 1 := by omega
    have e2 : x + y + z + 2 = x + y + z + 1 + 1 := by omega
    have e3 : y + x + z + 1 = x + y + z + 1 := by omega
    rw [e1, e2, e3, factorial_step (x + y + z + 1), factorial_step z]
    have hx : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast x.factorial_ne_zero
    have hy : (y.factorial : ℝ) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
    have hz : (z.factorial : ℝ) ≠ 0 := by exact_mod_cast z.factorial_ne_zero
    have hs : ((x + y + z + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (x + y + z + 1).factorial_ne_zero
    push_cast
    have h1 : (x : ℝ) + y + z + 1 + 1 ≠ 0 := by positivity
    have h2 : (x : ℝ) + z + 1 ≠ 0 := by positivity
    have h3 : (x : ℝ) + z + 2 ≠ 0 := by positivity
    have h4 : (y : ℝ) + z + 1 ≠ 0 := by positivity
    have h5 : (y : ℝ) + z + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem sixJ_upper_param (x y z : ℕ) :
    sixJ (x + (y + 1)) (x + z) (y + 1 + z) 1 (y + z) (x + z + 1) =
      (-1 : ℝ) ^ (x + y + z + 1) *
        √(((y : ℝ) + 1) * ((x : ℝ) + 1) /
          (((x : ℝ) + z + 1) * ((x : ℝ) + z + 2) * (((y : ℝ) + z + 1) * ((y : ℝ) + z + 2)))) := by
  have hadm : Triad (x + (y + 1)) (x + z) (y + 1 + z) ∧
      Triad (x + (y + 1)) (y + z) (x + z + 1) ∧
      Triad 1 (x + z) (x + z + 1) ∧ Triad 1 (y + z) (y + 1 + z) := by
    unfold Triad
    omega
  have t2 : triangleCoeff (x + (y + 1)) (y + z) (x + z + 1) =
      √((y.factorial : ℝ) * ((x + 1).factorial : ℝ) * (z.factorial : ℝ) /
        ((y + (x + 1) + z + 1).factorial : ℝ)) := by
    have e1 : x + (y + 1) = y + (x + 1) := by omega
    have e2 : x + z + 1 = x + 1 + z := by omega
    rw [e1, e2]
    exact triangleCoeff_param y (x + 1) z
  have t4 : triangleCoeff 1 (y + z) (y + 1 + z) =
      √(1 / ((((y + z : ℕ) : ℝ) + 1) * (((y + z : ℕ) : ℝ) + 2))) := by
    have e1 : y + 1 + z = y + z + 1 := by omega
    rw [e1]
    exact triangleCoeff_half_up (y + z)
  unfold sixJ
  rw [ite_eq_left hadm, triangleCoeff_param x (y + 1) z, t2, triangleCoeff_half_up (x + z), t4,
    racahSum_upper]
  apply sqrt_four_mul
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · have e1 : x + (y + 1) + z + 1 = x + y + z + 2 := by omega
    have e3 : y + (x + 1) + z + 1 = x + y + z + 2 := by omega
    rw [e1, e3, factorial_step x, factorial_step y]
    have hx : (x.factorial : ℝ) ≠ 0 := by exact_mod_cast x.factorial_ne_zero
    have hy : (y.factorial : ℝ) ≠ 0 := by exact_mod_cast y.factorial_ne_zero
    have hz : (z.factorial : ℝ) ≠ 0 := by exact_mod_cast z.factorial_ne_zero
    have hs : ((x + y + z + 2).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (x + y + z + 2).factorial_ne_zero
    push_cast
    have h2 : (x : ℝ) + z + 1 ≠ 0 := by positivity
    have h3 : (x : ℝ) + z + 2 ≠ 0 := by positivity
    have h4 : (y : ℝ) + z + 1 ≠ 0 := by positivity
    have h5 : (y : ℝ) + z + 2 ≠ 0 := by positivity
    field_simp

theorem triad_param {a b c : ℕ} (h : Triad a b c) :
    ∃ x y z : ℕ, a = x + y ∧ b = x + z ∧ c = y + z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨(a + b - c) / 2, (a + c - b) / 2, (b + c - a) / 2, by omega, by omega, by omega⟩

theorem sixJ_half_lower {a b c : ℕ} (h : Triad a b c) (hb : 0 < b) (hc : 0 < c) :
    sixJ a b c 1 (c - 1) (b - 1) =
      (-1 : ℝ) ^ ((a + b + c) / 2) *
        √((((a : ℝ) + b + c) / 2 + 1) * (((b : ℝ) + c - a) / 2) /
          ((b : ℝ) * (b + 1) * (c * (c + 1)))) := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ := triad_param h
  rcases z with _ | z
  · have hn : ¬ Triad (x + y) (y + 0 - 1) (x + 0 - 1) := by
      unfold Triad
      omega
    have hz : ((x + 0 : ℕ) : ℝ) + ((y + 0 : ℕ) : ℝ) - ((x + y : ℕ) : ℝ) = 0 := by
      push_cast
      ring
    unfold sixJ
    rw [ite_eq_right (fun hh => hn hh.2.1), hz]
    simp
  · have e1 : y + (z + 1) - 1 = y + z := by omega
    have e2 : x + (z + 1) - 1 = x + z := by omega
    have e3 : (x + y + (x + (z + 1)) + (y + (z + 1))) / 2 = x + y + z + 1 := by omega
    rw [e1, e2, e3, sixJ_lower_param]
    congr 2
    push_cast
    congr 1 <;> ring

theorem sixJ_half_upper {a b c : ℕ} (h : Triad a b c) (hc : 0 < c) :
    sixJ a b c 1 (c - 1) (b + 1) =
      (-1 : ℝ) ^ ((a + b + c) / 2) *
        √((((a : ℝ) + c - b) / 2) * (((a : ℝ) + b - c) / 2 + 1) /
          (((b : ℝ) + 1) * (b + 2) * (c * (c + 1)))) := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ := triad_param h
  rcases y with _ | y
  · have hn : ¬ Triad (x + 0) (0 + z - 1) (x + z + 1) := by
      unfold Triad
      omega
    have hz : ((x + 0 : ℕ) : ℝ) + ((0 + z : ℕ) : ℝ) - ((x + z : ℕ) : ℝ) = 0 := by
      push_cast
      ring
    unfold sixJ
    rw [ite_eq_right (fun hh => hn hh.2.1), hz]
    simp
  · have e1 : y + 1 + z - 1 = y + z := by omega
    have e3 : (x + (y + 1) + (x + z) + (y + 1 + z)) / 2 = x + y + z + 1 := by omega
    rw [e1, e3, sixJ_upper_param]
    congr 2
    push_cast
    congr 1 <;> ring

def edgeAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))

theorem cos_edgeAngle {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    Real.cos (edgeAngle a b c) = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
  have hbc : 0 < 2 * b * c := by positivity
  unfold edgeAngle
  apply Real.cos_arccos
  · rw [le_div_iff₀ hbc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ a + b + c)]
  · rw [div_le_iff₀ hbc]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)]

theorem cos_half_edgeAngle {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    Real.cos (edgeAngle a b c / 2) =
      √(((a + b + c) / 2) * ((b + c - a) / 2) / (b * c)) := by
  have h0 : 0 ≤ edgeAngle a b c := Real.arccos_nonneg _
  have hpi : edgeAngle a b c ≤ Real.pi := Real.arccos_le_pi _
  rw [Real.cos_half (by linarith [Real.pi_pos]) hpi, cos_edgeAngle hb hc h1 h2 h3]
  congr 1
  field_simp
  ring

theorem sin_half_edgeAngle {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h1 : a ≤ b + c) (h2 : b ≤ a + c) (h3 : c ≤ a + b) :
    Real.sin (edgeAngle a b c / 2) =
      √(((a + c - b) / 2) * ((a + b - c) / 2) / (b * c)) := by
  have h0 : 0 ≤ edgeAngle a b c := Real.arccos_nonneg _
  have hpi : edgeAngle a b c ≤ Real.pi := Real.arccos_le_pi _
  rw [Real.sin_half_eq_sqrt h0 (by linarith [Real.pi_pos]), cos_edgeAngle hb hc h1 h2 h3]
  congr 1
  field_simp
  ring

theorem edgeAngle_eq_angle {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q r : P) (hp : p ≠ q) (hr : r ≠ q) :
    edgeAngle (dist p r) (dist p q) (dist r q) = EuclideanGeometry.angle p q r := by
  have h1 : dist p q ≠ 0 := dist_ne_zero.mpr hp
  have h2 : dist r q ≠ 0 := dist_ne_zero.mpr hr
  have hl : dist p r ^ 2 = dist p q ^ 2 + dist r q ^ 2 -
      2 * (Real.cos (EuclideanGeometry.angle p q r) * (dist p q * dist r q)) := by
    unfold EuclideanGeometry.angle
    rw [dist_eq_norm_vsub V p r, dist_eq_norm_vsub V p q, dist_eq_norm_vsub V r q,
      InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← vsub_sub_vsub_cancel_right p r q,
      norm_sub_sq_real]
    ring
  have hv : (dist p q ^ 2 + dist r q ^ 2 - dist p r ^ 2) / (2 * dist p q * dist r q) =
      Real.cos (EuclideanGeometry.angle p q r) := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)]
    linarith
  unfold edgeAngle
  rw [hv]
  exact Real.arccos_cos (EuclideanGeometry.angle_nonneg p q r) (EuclideanGeometry.angle_le_pi p q r)

theorem triad_scale {a b c : ℕ} (h : Triad a b c) (n : ℕ) : Triad (n * a) (n * b) (n * c) := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ := triad_param h
  simp only [Nat.mul_add]
  unfold Triad
  omega

theorem signed_sqrt_mul (n : ℕ) {K R : ℝ} (hK : 0 ≤ K) :
    (-1 : ℝ) ^ n * √K * ((-1 : ℝ) ^ n * √R) = √(K * R) := by
  have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [Real.sqrt_mul hK]
  linear_combination (√K * √R) * hs

def rescaledLower (a b c n : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((n * a + n * b + n * c) / 2) *
    √((((n * b : ℕ) : ℝ) + 1) * (((n * c : ℕ) : ℝ) + 1)) *
    sixJ (n * a) (n * b) (n * c) 1 (n * c - 1) (n * b - 1)

def rescaledUpper (a b c n : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((n * a + n * b + n * c) / 2) *
    √((((n * b : ℕ) : ℝ) + 1) * (((n * c : ℕ) : ℝ) + 1)) *
    sixJ (n * a) (n * b) (n * c) 1 (n * c - 1) (n * b + 1)

theorem rescaledLower_eq {a b c n : ℕ} (h : Triad a b c) (hb : 0 < b) (hc : 0 < c)
    (hn : 0 < n) :
    rescaledLower a b c n =
      √((((a : ℝ) + b + c) / 2 + 1 / (n : ℝ)) * (((b : ℝ) + c - a) / 2) / ((b : ℝ) * c)) := by
  have hK : (0 : ℝ) ≤ (((n * b : ℕ) : ℝ) + 1) * (((n * c : ℕ) : ℝ) + 1) := by positivity
  unfold rescaledLower
  rw [sixJ_half_lower (triad_scale h n) (Nat.mul_pos hn hb) (Nat.mul_pos hn hc),
    signed_sqrt_mul _ hK]
  congr 1
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) * b + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) * c + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem rescaledUpper_eq {a b c n : ℕ} (h : Triad a b c) (hb : 0 < b) (hc : 0 < c)
    (hn : 0 < n) :
    rescaledUpper a b c n =
      √((((a : ℝ) + c - b) / 2) * (((a : ℝ) + b - c) / 2 + 1 / (n : ℝ)) /
        (((b : ℝ) + 2 * (1 / (n : ℝ))) * c)) := by
  have hK : (0 : ℝ) ≤ (((n * b : ℕ) : ℝ) + 1) * (((n * c : ℕ) : ℝ) + 1) := by positivity
  unfold rescaledUpper
  rw [sixJ_half_upper (triad_scale h n) (Nat.mul_pos hn hc),
    signed_sqrt_mul _ hK]
  congr 1
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) * b + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) * c + 1 ≠ 0 := by positivity
  have h3 : (n : ℝ) * b + 2 ≠ 0 := by positivity
  push_cast
  field_simp

theorem triad_real {a b c : ℕ} (h : Triad a b c) :
    (a : ℝ) ≤ b + c ∧ (b : ℝ) ≤ a + c ∧ (c : ℝ) ≤ a + b :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1⟩

theorem sixJ_half_lower_limit {a b c : ℕ} (h : Triad a b c) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (rescaledLower a b c) atTop (𝓝 (Real.cos (edgeAngle a b c / 2))) := by
  obtain ⟨h1, h2, h3⟩ := triad_real h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [cos_half_edgeAngle hb' hc' h1 h2 h3]
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hg : Continuous (fun u : ℝ =>
      √((((a : ℝ) + b + c) / 2 + u) * (((b : ℝ) + c - a) / 2) / ((b : ℝ) * c))) := by
    apply Continuous.sqrt
    apply Continuous.div_const
    fun_prop
  have hlim := (hg.tendsto 0).comp ht
  simp only [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rescaledLower_eq h hb hc hn).symm

theorem sixJ_half_upper_limit {a b c : ℕ} (h : Triad a b c) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (rescaledUpper a b c) atTop (𝓝 (Real.sin (edgeAngle a b c / 2))) := by
  obtain ⟨h1, h2, h3⟩ := triad_real h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [sin_half_edgeAngle hb' hc' h1 h2 h3]
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hg : ContinuousAt (fun u : ℝ =>
      √((((a : ℝ) + c - b) / 2) * (((a : ℝ) + b - c) / 2 + u) / (((b : ℝ) + 2 * u) * c))) 0 := by
    have hnum : Continuous (fun u : ℝ =>
        ((a : ℝ) + c - b) / 2 * (((a : ℝ) + b - c) / 2 + u)) := by
      fun_prop
    have hden : Continuous (fun u : ℝ => ((b : ℝ) + 2 * u) * c) := by
      fun_prop
    have h0 : ((b : ℝ) + 2 * 0) * c ≠ 0 := by
      rw [mul_zero, add_zero]
      exact (mul_pos hb' hc').ne'
    exact (hnum.continuousAt.div hden.continuousAt h0).sqrt
  have hlim := hg.tendsto.comp ht
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (rescaledUpper_eq h hb hc hn).symm

theorem sixJ_half_limit_of_triangle {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (p q r : P) {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (heven : (a + b + c) % 2 = 0) (hpr : dist p r = a) (hpq : dist p q = b)
    (hrq : dist r q = c) :
    Tendsto (rescaledLower a b c) atTop (𝓝 (Real.cos (EuclideanGeometry.angle p q r / 2))) ∧
      Tendsto (rescaledUpper a b c) atTop
        (𝓝 (Real.sin (EuclideanGeometry.angle p q r / 2))) := by
  have t1 : (a : ℝ) ≤ b + c := by
    have := dist_triangle p q r
    rwa [dist_comm q r, hpr, hpq, hrq] at this
  have t2 : (b : ℝ) ≤ a + c := by
    have := dist_triangle p r q
    rwa [hpr, hpq, hrq] at this
  have t3 : (c : ℝ) ≤ a + b := by
    have := dist_triangle r p q
    rwa [dist_comm r p, hpr, hpq, hrq] at this
  have h : Triad a b c :=
    ⟨by exact_mod_cast t1, by exact_mod_cast t2, by exact_mod_cast t3, heven⟩
  have hp : p ≠ q := by
    rw [← dist_pos, hpq]
    exact_mod_cast hb
  have hr : r ≠ q := by
    rw [← dist_pos, hrq]
    exact_mod_cast hc
  have he := edgeAngle_eq_angle p q r hp hr
  rw [hpr, hpq, hrq] at he
  rw [← he]
  exact ⟨sixJ_half_lower_limit h hb hc, sixJ_half_upper_limit h hb hc⟩

theorem triad_two : Triad 2 2 2 := by
  unfold Triad
  omega

theorem sixJ_one_one_one_half : sixJ 2 2 2 1 1 1 = -(1 / 3) := by
  have h := sixJ_half_lower triad_two two_pos two_pos
  have hv : ((((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) / 2 + 1) *
      ((((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / 2) /
        (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1))) =
      (1 / 3) ^ 2 := by
    norm_num
  rw [hv, Real.sqrt_sq (by norm_num)] at h
  calc sixJ 2 2 2 1 1 1 = (-1 : ℝ) ^ ((2 + 2 + 2) / 2) * (1 / 3) := h
    _ = -(1 / 3) := by norm_num

theorem equilateral_limit :
    Tendsto (rescaledLower 2 2 2) atTop (𝓝 (√3 / 2)) ∧
      Tendsto (rescaledUpper 2 2 2) atTop (𝓝 (1 / 2)) := by
  have hang : edgeAngle ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = Real.pi / 3 := by
    unfold edgeAngle
    rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_three]
    congr 1
    norm_num
  have h6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  have hl := sixJ_half_lower_limit triad_two two_pos two_pos
  have hu := sixJ_half_upper_limit triad_two two_pos two_pos
  rw [hang, h6] at hl hu
  rw [Real.cos_pi_div_six] at hl
  rw [Real.sin_pi_div_six] at hu
  exact ⟨hl, hu⟩

assert_no_sorry sixJ_half_lower
assert_no_sorry sixJ_half_upper
assert_no_sorry sixJ_half_lower_limit
assert_no_sorry sixJ_half_upper_limit
assert_no_sorry sixJ_half_limit_of_triangle
assert_no_sorry sixJ_one_one_one_half
assert_no_sorry equilateral_limit
assert_pure_kernel sixJ_half_lower
assert_pure_kernel sixJ_half_upper
assert_pure_kernel sixJ_half_lower_limit
assert_pure_kernel sixJ_half_upper_limit
assert_pure_kernel sixJ_half_limit_of_triangle
assert_pure_kernel sixJ_one_one_one_half
assert_pure_kernel equilateral_limit

end PhysProof.Pregeometry.EdmondsLimit
