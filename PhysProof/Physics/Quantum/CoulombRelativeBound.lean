import PhysProof.Physics.Quantum.CoulombSymmetry

/-! Coulomb Relative Bound — Hardy's inequality bounds the potential by the gradient. -/

noncomputable section
namespace PhysProof.HydrogenForm
open MeasureTheory CoulombAtom LineDeriv
open scoped LineDeriv InnerProductSpace

theorem potentialTest_norm_sq (Z : ℝ) (f : SchwartzMap Space ℂ) :
    ‖potentialTest Z f‖ ^ 2 = ∫ x, ‖(Z / ‖x‖ : ℝ) • f x‖ ^ 2 := by
  have hi : ⟪potentialTest Z f, potentialTest Z f⟫_ℂ =
      ((∫ x, ‖(Z / ‖x‖ : ℝ) • f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(coulombPotential_memLp Z f).coeFn_toLp] with x hx
    change inner ℂ (((coulombPotential_memLp Z f).toLp _ : Space → ℂ) x)
      (((coulombPotential_memLp Z f).toLp _ : Space → ℂ) x) = _
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  calc
    _ = (⟪potentialTest Z f, potentialTest Z f⟫_ℂ).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = _ := congrArg Complex.re hi

theorem schwartz_kinetic_energy (f : SchwartzMap Space ℂ) :
    (∑ a : Fin 3, ∫ x, ‖(∂_{EuclideanSpace.single a (1 : ℝ)} f) x‖ ^ 2) =
      2 * (⟪schwartzEmbedding f, schwartzEmbedding (kineticTest f)⟫_ℂ).re := by
  have he (a : Fin 3) :
      ((∫ x, ‖(∂_{EuclideanSpace.single a (1 : ℝ)} f) x‖ ^ 2 : ℝ) : ℂ) =
        -⟪schwartzEmbedding f, schwartzEmbedding
          (∂_{EuclideanSpace.single a (1 : ℝ)}
            (∂_{EuclideanSpace.single a (1 : ℝ)} f))⟫_ℂ := by
    change _ = -inner ℂ (f.toLp 2 volume)
      ((∂_{EuclideanSpace.single a (1 : ℝ)}
        (∂_{EuclideanSpace.single a (1 : ℝ)} f) : SchwartzMap Space ℂ).toLp 2 volume)
    simpa only [SchwartzMap.inner_toL2_toL2_eq, RCLike.inner_apply', starRingEnd_apply] using
      schwartz_gradient_energy f (EuclideanSpace.single a (1 : ℝ))
  have hc :
      ((∑ a : Fin 3, ∫ x, ‖(∂_{EuclideanSpace.single a (1 : ℝ)} f) x‖ ^ 2 : ℝ) : ℂ) =
        2 * ⟪schwartzEmbedding f, schwartzEmbedding (kineticTest f)⟫_ℂ := by
    simp only [kineticTest, map_smul, map_sum, inner_smul_right, inner_sum,
      Complex.ofReal_sum, he, Finset.sum_neg_distrib]
    ring
  have h := congrArg Complex.re hc
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] using h

theorem potentialTest_norm_sq_le (Z : ℝ) (f : SchwartzMap Space ℂ) :
    ‖potentialTest Z f‖ ^ 2 ≤
      8 * Z ^ 2 * ‖schwartzEmbedding f‖ * ‖schwartzEmbedding (kineticTest f)‖ := by
  rw [potentialTest_norm_sq]
  have hh := coulombPotential_sq_integral_le Z f
  rw [schwartz_kinetic_energy] at hh
  have hc := re_inner_le_norm (𝕜 := ℂ)
    (schwartzEmbedding f) (schwartzEmbedding (kineticTest f))
  change (⟪schwartzEmbedding f, schwartzEmbedding (kineticTest f)⟫_ℂ).re ≤ _ at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 8 * Z ^ 2 by positivity)]

theorem potentialTest_relative_bound (Z : ℝ) (f : SchwartzMap Space ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ‖potentialTest Z f‖ ≤ ε * ‖schwartzEmbedding (kineticTest f)‖ +
      (2 * Z ^ 2 / ε) * ‖schwartzEmbedding f‖ := by
  have hs := potentialTest_norm_sq_le Z f
  have hm : ε * (2 * Z ^ 2 / ε) = 2 * Z ^ 2 := by
    field_simp
  have hn : 0 ≤ ε * ‖schwartzEmbedding (kineticTest f)‖ +
      (2 * Z ^ 2 / ε) * ‖schwartzEmbedding f‖ := by positivity
  have hcross :
      (ε * ‖schwartzEmbedding (kineticTest f)‖) *
        ((2 * Z ^ 2 / ε) * ‖schwartzEmbedding f‖) =
      2 * Z ^ 2 * ‖schwartzEmbedding f‖ * ‖schwartzEmbedding (kineticTest f)‖ := by
    calc
      _ = (ε * (2 * Z ^ 2 / ε)) *
          (‖schwartzEmbedding f‖ * ‖schwartzEmbedding (kineticTest f)‖) := by ring
      _ = _ := by rw [hm]; ring
  nlinarith [sq_nonneg (ε * ‖schwartzEmbedding (kineticTest f)‖ -
    (2 * Z ^ 2 / ε) * ‖schwartzEmbedding f‖)]

example (f : SchwartzMap Space ℂ) :
    ‖potentialTest 1 f‖ ≤ ‖schwartzEmbedding (kineticTest f)‖ +
      2 * ‖schwartzEmbedding f‖ := by
  simpa using potentialTest_relative_bound 1 f 1 (by norm_num)
assert_pure_kernel potentialTest_norm_sq
assert_pure_kernel schwartz_kinetic_energy
assert_pure_kernel potentialTest_norm_sq_le
assert_pure_kernel potentialTest_relative_bound
end PhysProof.HydrogenForm
