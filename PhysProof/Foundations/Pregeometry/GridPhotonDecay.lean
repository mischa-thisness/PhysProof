import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Photon Decay with First-Order Energy Shifts — If light is shifted, collinear decay is allowed by energy at high momentum for the given shifts of light, electron and positron or for all three with opposite sign. No rates. -/

namespace PhysProof.Pregeometry

noncomputable def shiftedPhotonEnergy (a k : ℝ) : ℝ := k + a * k ^ 2

noncomputable def shiftedFermionEnergy (m a p : ℝ) : ℝ := √(p ^ 2 + m ^ 2) + a * p ^ 2

def CollinearDecayOpen (a e e' m k : ℝ) : Prop :=
  ∃ x ∈ Set.Ioo (0 : ℝ) 1,
    shiftedFermionEnergy m e (x * k) + shiftedFermionEnergy m e' ((1 - x) * k)
      < shiftedPhotonEnergy a k

theorem sqrt_sq_add_sq_le {p : ℝ} (hp : 0 < p) (m : ℝ) :
    √(p ^ 2 + m ^ 2) ≤ p + m ^ 2 / (2 * p) := by
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h : (p + m ^ 2 / (2 * p)) ^ 2 = p ^ 2 + m ^ 2 + (m ^ 2 / (2 * p)) ^ 2 := by
    field_simp
    ring
  rw [h]
  linarith [sq_nonneg (m ^ 2 / (2 * p))]

theorem not_collinearDecayOpen_zero (m k : ℝ) :
    ¬ CollinearDecayOpen 0 0 0 m k := by
  rintro ⟨x, ⟨hx0, hx1⟩, h⟩
  simp only [shiftedFermionEnergy, shiftedPhotonEnergy, zero_mul, add_zero] at h
  have h₁ : x * k ≤ √((x * k) ^ 2 + m ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m])
  have h₂ : (1 - x) * k ≤ √(((1 - x) * k) ^ 2 + m ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg m])
  linarith [show x * k + (1 - x) * k = k by ring]

theorem collinearDecayOpen_of_threshold {a e e' m k x : ℝ} (hk : 0 < k)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (h : m ^ 2 / (2 * x * (1 - x)) < (a - e * x ^ 2 - e' * (1 - x) ^ 2) * k ^ 3) :
    CollinearDecayOpen a e e' m k := by
  refine ⟨x, hx, ?_⟩
  obtain ⟨hx0, hx1⟩ := hx
  have hy : 0 < 1 - x := by linarith
  have h₁ := sqrt_sq_add_sq_le (mul_pos hx0 hk) m
  have h₂ := sqrt_sq_add_sq_le (mul_pos hy hk) m
  have hsum : m ^ 2 / (2 * (x * k)) + m ^ 2 / (2 * ((1 - x) * k)) =
      m ^ 2 / (2 * x * (1 - x)) / k := by
    field_simp
    ring
  have hlt : m ^ 2 / (2 * x * (1 - x)) / k < (a - e * x ^ 2 - e' * (1 - x) ^ 2) * k ^ 2 := by
    rw [div_lt_iff₀ hk]
    linarith [h, show (a - e * x ^ 2 - e' * (1 - x) ^ 2) * k ^ 2 * k =
      (a - e * x ^ 2 - e' * (1 - x) ^ 2) * k ^ 3 by ring]
  simp only [shiftedFermionEnergy, shiftedPhotonEnergy]
  linarith [h₁, h₂, hsum, hlt, show (a - e * x ^ 2 - e' * (1 - x) ^ 2) * k ^ 2 =
    a * k ^ 2 - e * (x * k) ^ 2 - e' * ((1 - x) * k) ^ 2 by ring]

theorem exists_momentum_collinearDecayOpen {a e e' x : ℝ} (m : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (h : 0 < a - e * x ^ 2 - e' * (1 - x) ^ 2) :
    ∃ K, ∀ k, K < k → CollinearDecayOpen a e e' m k := by
  set d := a - e * x ^ 2 - e' * (1 - x) ^ 2 with hd
  refine ⟨max 1 (m ^ 2 / (2 * x * (1 - x)) / d), fun k hk => ?_⟩
  have hk1 : 1 < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hck := lt_of_le_of_lt (le_max_right 1 _) hk
  rw [div_lt_iff₀ h] at hck
  refine collinearDecayOpen_of_threshold (by linarith) hx (hck.trans_le ?_)
  rw [← hd, mul_comm k d]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hk1.le (by norm_num)) h.le

theorem eq_zero_of_no_excess {a e e' : ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, a - e * x ^ 2 - e' * (1 - x) ^ 2 = 0) :
    a = 0 ∧ e = 0 ∧ e' = 0 := by
  have h₁ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have h₂ := h (1 / 4) ⟨by norm_num, by norm_num⟩
  have h₃ := h (3 / 4) ⟨by norm_num, by norm_num⟩
  norm_num at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem collinearDecayOpen_or_neg {a : ℝ} (ha : a ≠ 0) (e e' m : ℝ) :
    (∃ K, ∀ k, K < k → CollinearDecayOpen a e e' m k) ∨
      ∃ K, ∀ k, K < k → CollinearDecayOpen (-a) (-e) (-e') m k := by
  have hex : ∃ x ∈ Set.Ioo (0 : ℝ) 1, a - e * x ^ 2 - e' * (1 - x) ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ha (eq_zero_of_no_excess hcon).1
  obtain ⟨x, hx, hne⟩ := hex
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr (exists_momentum_collinearDecayOpen m hx (by linarith))
  · exact Or.inl (exists_momentum_collinearDecayOpen m hx hpos)

assert_pure_kernel sqrt_sq_add_sq_le
assert_pure_kernel not_collinearDecayOpen_zero
assert_pure_kernel collinearDecayOpen_of_threshold
assert_pure_kernel exists_momentum_collinearDecayOpen
assert_pure_kernel eq_zero_of_no_excess
assert_pure_kernel collinearDecayOpen_or_neg

end PhysProof.Pregeometry
