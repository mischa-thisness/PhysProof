import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Dirichlet Box (Frequency Floor from the Eigen-ODE) — The frequency floor of a field confined between ideal walls, derived rather than defined. -/

namespace PhysProof

theorem const_of_hasDerivAt_zero (g : ℝ → ℝ) (hg : ∀ x, HasDerivAt g 0 x) (x : ℝ) :
    g x = g 0 := by
  have hd : Differentiable ℝ g := fun x => (hg x).differentiableAt
  exact is_const_of_deriv_eq_zero hd (fun x => (hg x).deriv) x 0

theorem dirichlet_mode_quantized (L k : ℝ) (hL : 0 < L) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hode : ∀ x, deriv (deriv f) x = -(k ^ 2) * f x)
    (h0 : f 0 = 0) (hLz : f L = 0) (hne : ∃ x ∈ Set.Icc 0 L, f x ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ k * L = n * Real.pi := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp (by convert hf using 1 <;> norm_num)
    exact h.2.2.differentiable (by norm_num)
  have hdf : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf1 x).hasDerivAt
  have hddf : ∀ x, HasDerivAt (deriv f) (-(k ^ 2) * f x) x := by
    intro x; rw [← hode x]; exact (hf2 x).hasDerivAt
  have hsin : ∀ x, HasDerivAt (fun x => Real.sin (k * x)) (Real.cos (k * x) * k) x := by
    intro x
    have := (Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    convert this using 1 <;> first | rfl | simp
  have hcos : ∀ x, HasDerivAt (fun x => Real.cos (k * x)) (-Real.sin (k * x) * k) x := by
    intro x
    have := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    convert this using 1 <;> first | rfl | simp
  set A : ℝ → ℝ := fun x => deriv f x * Real.cos (k * x) + k * f x * Real.sin (k * x) with hA
  have hAd : ∀ x, HasDerivAt A 0 x := by
    intro x
    have h := (((hddf x).mul (hcos x)).add (((hdf x).const_mul k).mul (hsin x)))
    convert h using 1
    ring
  set B : ℝ → ℝ := fun x => k * f x * Real.cos (k * x) - deriv f x * Real.sin (k * x) with hB
  have hBd : ∀ x, HasDerivAt B 0 x := by
    intro x
    have h := ((((hdf x).const_mul k).mul (hcos x)).sub ((hddf x).mul (hsin x)))
    convert h using 1
    ring
  have hA0 : ∀ x, A x = deriv f 0 := by
    intro x; rw [const_of_hasDerivAt_zero A hAd x]; simp [hA]
  have hB0 : ∀ x, B x = 0 := by
    intro x; rw [const_of_hasDerivAt_zero B hBd x]; simp [hB, h0]
  have hclosed : ∀ x, k * f x = deriv f 0 * Real.sin (k * x) := by
    intro x
    have ha := hA0 x
    have hb := hB0 x
    simp only [hA, hB] at ha hb
    have hsc := Real.sin_sq_add_cos_sq (k * x)
    have e1 : k * f x = k * f x * (Real.sin (k * x) ^ 2 + Real.cos (k * x) ^ 2) := by
      rw [hsc]; ring
    rw [e1]
    have : k * f x * (Real.sin (k * x) ^ 2 + Real.cos (k * x) ^ 2) =
        (deriv f x * Real.cos (k * x) + k * f x * Real.sin (k * x)) * Real.sin (k * x) +
        (k * f x * Real.cos (k * x) - deriv f x * Real.sin (k * x)) * Real.cos (k * x) := by
      ring
    rw [this, ha, hb]; ring
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  by_cases hk : k = 0
  ·
    subst hk
    have hconst : ∀ x, deriv f x = deriv f 0 := by
      intro x
      have := hA0 x
      simpa [hA] using this
    set C : ℝ → ℝ := fun x => f x - deriv f 0 * x with hC
    have hCd : ∀ x, HasDerivAt C 0 x := by
      intro x
      have h := (hdf x).sub ((hasDerivAt_id x).const_mul (deriv f 0))
      convert h using 1
      · rfl
      · rw [hconst x]; simp
    have hlin : ∀ x, f x = deriv f 0 * x := by
      intro x
      have := const_of_hasDerivAt_zero C hCd x
      simp [hC, h0] at this
      linarith
    have hd0 : deriv f 0 = 0 := by
      have := hlin L
      rw [hLz] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact h
      · exact absurd h hL.ne'
    exact absurd (show f x₀ = 0 by rw [hlin x₀, hd0, zero_mul]) hfx₀
  ·
    have hd0 : deriv f 0 ≠ 0 := by
      intro hd
      apply hfx₀
      have := hclosed x₀
      rw [hd, zero_mul] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hk
      · exact h
    have hsinL : Real.sin (k * L) = 0 := by
      have := hclosed L
      rw [hLz, mul_zero] at this
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hd0
      · exact h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsinL
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      rcases hn.symm with h | h
      · exact hL.ne' h
      · exact hk h
    exact ⟨n, hn0, hn.symm⟩

theorem dirichlet_mode_wavenumber_ge (L k : ℝ) (hL : 0 < L) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hode : ∀ x, deriv (deriv f) x = -(k ^ 2) * f x)
    (h0 : f 0 = 0) (hLz : f L = 0) (hne : ∃ x ∈ Set.Icc 0 L, f x ≠ 0) :
    Real.pi / L ≤ |k| := by
  obtain ⟨n, hn0, hn⟩ := dirichlet_mode_quantized L k hL f hf hode h0 hLz hne
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  rw [div_le_iff₀ hL]
  have hkL : |k| * L = |(n : ℝ)| * Real.pi := by
    rw [← abs_of_pos hL, ← abs_mul, hn, abs_mul, abs_of_pos Real.pi_pos]
  rw [hkL]
  nlinarith [Real.pi_pos]

structure DirichletEigenmode (L : ℝ) where
  k : ℝ
  f : ℝ → ℝ
  hf : ContDiff ℝ 2 f
  hode : ∀ x, deriv (deriv f) x = -(k ^ 2) * f x
  h0 : f 0 = 0
  hL : f L = 0
  hne : ∃ x ∈ Set.Icc 0 L, f x ≠ 0

theorem DirichletEigenmode.freq_ge {L : ℝ} (hL : 0 < L) (m : DirichletEigenmode L) :
    Real.pi / L ≤ |m.k| :=
  dirichlet_mode_wavenumber_ge L m.k hL m.f m.hf m.hode m.h0 m.hL m.hne

theorem DirichletEigenmode.quantized {L : ℝ} (hL : 0 < L) (m : DirichletEigenmode L) :
    ∃ n : ℤ, n ≠ 0 ∧ m.k * L = n * Real.pi :=
  dirichlet_mode_quantized L m.k hL m.f m.hf m.hode m.h0 m.hL m.hne

theorem sin_deriv2 (k x : ℝ) :
    deriv (deriv (fun x => Real.sin (k * x))) x = -(k ^ 2) * Real.sin (k * x) := by
  have h1 : deriv (fun x => Real.sin (k * x)) = fun x => k * Real.cos (k * x) := by
    funext y
    have := (Real.hasDerivAt_sin (k * y)).comp y ((hasDerivAt_id y).const_mul k)
    convert this.deriv using 1 <;> first | rfl | ring
  rw [h1]
  have h2 : HasDerivAt (fun x => Real.cos (k * x)) (-Real.sin (k * x) * k) x := by
    have := (Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    convert this using 1 <;> first | rfl | simp
  rw [(h2.const_mul k).deriv]; ring

noncomputable def sinMode (L : ℝ) (hL : 0 < L) (n : ℕ) : DirichletEigenmode L where
  k := ((n : ℝ) + 1) * Real.pi / L
  f := fun x => Real.sin (((n : ℝ) + 1) * Real.pi / L * x)
  hf := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  hode := fun x => sin_deriv2 _ x
  h0 := by simp
  hL := by
    rw [div_mul_cancel₀ _ hL.ne']
    have := Real.sin_nat_mul_pi (n + 1)
    push_cast at this
    exact this
  hne := by
    refine ⟨L / (2 * ((n : ℝ) + 1)), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    · have : ((n : ℝ) + 1) * Real.pi / L * (L / (2 * ((n : ℝ) + 1))) = Real.pi / 2 := by
        field_simp
      rw [this, Real.sin_pi_div_two]; norm_num

theorem sinMode_abs_k (L : ℝ) (hL : 0 < L) (n : ℕ) :
    |(sinMode L hL n).k| = ((n : ℝ) + 1) * Real.pi / L :=
  abs_of_pos (by change 0 < ((n : ℝ) + 1) * Real.pi / L; positivity)

example (L : ℝ) (hL : 0 < L) : |(sinMode L hL 0).k| = Real.pi / L := by
  rw [sinMode_abs_k]; push_cast; ring

example : Real.pi / 2 ≤ |(sinMode 2 (by norm_num) 3).k| :=
  (sinMode 2 (by norm_num) 3).freq_ge (by norm_num)

example : ∃ n : ℤ, n ≠ 0 ∧ (sinMode 1 one_pos 2).k * 1 = n * Real.pi :=
  (sinMode 1 one_pos 2).quantized one_pos

end PhysProof

namespace PhysProof
assert_no_sorry dirichlet_mode_quantized
assert_no_sorry dirichlet_mode_wavenumber_ge
assert_no_sorry DirichletEigenmode.freq_ge
assert_no_sorry DirichletEigenmode.quantized
assert_no_sorry sinMode
assert_no_sorry sinMode_abs_k
end PhysProof

namespace PhysProof
assert_pure_kernel dirichlet_mode_quantized
assert_pure_kernel dirichlet_mode_wavenumber_ge
assert_pure_kernel DirichletEigenmode.freq_ge
assert_pure_kernel sinMode
assert_pure_kernel sinMode_abs_k
end PhysProof
