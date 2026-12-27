import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Pigeonhole

/-! Direction test for a cubic grid — Three sky directions can always be hidden by turning the grid; seven directions, no three in a plane, cannot. -/

namespace PhysProof.Pregeometry

open scoped RealInnerProductSpace

abbrev SkySpace := EuclideanSpace ℝ (Fin 3)

noncomputable def gridPattern (b : OrthonormalBasis (Fin 3) ℝ SkySpace) (n : SkySpace) : ℝ :=
  ∏ j, ⟪b j, n⟫

theorem gridPattern_neg (b : OrthonormalBasis (Fin 3) ℝ SkySpace) (n : SkySpace) :
    gridPattern b (-n) = -gridPattern b n := by
  simp only [gridPattern, inner_neg_right, Fin.prod_univ_three]
  ring

theorem gridPattern_sq_le (b : OrthonormalBasis (Fin 3) ℝ SkySpace) {n : SkySpace}
    (hn : ‖n‖ = 1) : gridPattern b n ^ 2 ≤ 1 / 27 := by
  have h := b.sum_sq_norm_inner_right n
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hn] at h
  simp only [gridPattern, Fin.prod_univ_three]
  set x := ⟪b 0, n⟫
  set y := ⟪b 1, n⟫
  set z := ⟪b 2, n⟫
  have key : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p + q + r = 1 → p * q * r ≤ 1 / 27 := by
    intro p q r hp hq hr hs
    have hr' : r = 1 - p - q := by linarith
    subst hr'
    nlinarith [mul_nonneg hp (sq_nonneg (q - 1 / 3)), mul_nonneg hq (sq_nonneg (p - 1 / 3)),
      sq_nonneg (p - q), mul_nonneg hr (sq_nonneg (p - q)), sq_nonneg (p + q - 2 / 3),
      mul_nonneg hp hq, mul_nonneg (add_nonneg hp hq) (sq_nonneg (p + q - 2 / 3))]
  calc (x * y * z) ^ 2 = x ^ 2 * y ^ 2 * z ^ 2 := by ring
    _ ≤ 1 / 27 := key _ _ _ (sq_nonneg x) (sq_nonneg y) (sq_nonneg z) (by linarith)

theorem exists_unit_orthogonal_pair (u v : SkySpace) :
    ∃ w : SkySpace, ‖w‖ = 1 ∧ ⟪w, u⟫ = 0 ∧ ⟪w, v⟫ = 0 := by
  let W : Submodule ℝ SkySpace := Submodule.span ℝ {u, v}
  have hW : Module.finrank ℝ W ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({u, v} : Finset SkySpace)
    have h2 : ({u, v} : Finset SkySpace).card ≤ 2 := Finset.card_le_two
    have h3 := h.trans h2
    rwa [Finset.coe_pair] at h3
  have hne : Wᗮ ≠ ⊥ := by
    intro hbot
    have h := W.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hu : ⟪w, u⟫ = 0 := by
    rw [real_inner_comm]
    exact hw u (Submodule.subset_span (by simp))
  have hv : ⟪w, v⟫ = 0 := by
    rw [real_inner_comm]
    exact hw v (Submodule.subset_span (by simp))
  refine ⟨(‖w‖)⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [real_inner_smul_left, hu, mul_zero]
  · rw [real_inner_smul_left, hv, mul_zero]

theorem exists_orientation_hiding_three (n₁ n₂ n₃ : SkySpace) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ SkySpace,
      gridPattern b n₁ = 0 ∧ gridPattern b n₂ = 0 ∧ gridPattern b n₃ = 0 := by
  obtain ⟨z, hz, hz₁, hz₂⟩ := exists_unit_orthogonal_pair n₁ n₂
  obtain ⟨x, hx, hxz, hx₃⟩ := exists_unit_orthogonal_pair z n₃
  obtain ⟨y, hy, hyx, hyz⟩ := exists_unit_orthogonal_pair x z
  have ho : Orthonormal ℝ ![x, y, z] := by
    refine ⟨fun i => by fin_cases i <;> simp [hx, hy, hz], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
  let b := OrthonormalBasis.mk ho (by
    have h := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
    exact h.ge)
  have hb : ∀ i, b i = ![x, y, z] i := fun i => by simp [b]
  refine ⟨b, ?_, ?_, ?_⟩ <;> simp [gridPattern, Fin.prod_univ_three, hb, hz₁, hz₂, hx₃]

theorem exists_gridPattern_ne_zero_of_seven (n : Fin 7 → SkySpace)
    (hn : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → LinearIndependent ℝ ![n i, n j, n k])
    (b : OrthonormalBasis (Fin 3) ℝ SkySpace) : ∃ i, gridPattern b (n i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ i, ∃ j, ⟪b j, n i⟫ = 0 := fun i => by
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 (hcon i)
    exact ⟨j, hj⟩
  choose f hf using hzero
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by simp)
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.1 hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hr
  have hspan := (hn p q r hpq hpr hqr).span_eq_top_of_card_eq_finrank (by simp)
  have horth : b j ∈ (Submodule.span ℝ (Set.range ![n p, n q, n r]))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      rw [real_inner_comm]
      fin_cases i
      · simpa [hp] using hf p
      · simpa [hq] using hf q
      · simpa [hr] using hf r
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  exact b.toBasis.ne_zero j (by simpa using horth)

assert_pure_kernel gridPattern_neg
assert_pure_kernel gridPattern_sq_le
assert_pure_kernel exists_unit_orthogonal_pair
assert_pure_kernel exists_orientation_hiding_three
assert_pure_kernel exists_gridPattern_ne_zero_of_seven

end PhysProof.Pregeometry
