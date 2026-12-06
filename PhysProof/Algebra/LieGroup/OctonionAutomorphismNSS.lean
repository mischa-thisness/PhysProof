import PhysProof.Algebra.LieGroup.OctonionAutomorphismNorm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! No small subgroups of the octonion automorphism group — The exponential in any real Banach algebra is locally injective at zero. -/

noncomputable section

open Filter
open scoped Topology

namespace PhysProof.RealBanachAlgebra

theorem exists_power_neighborhood (A : Type*) [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∃ U ∈ nhds (1 : A),
      ∀ (X : A), (∀ k : ℕ, X ^ k ∈ U) → X = 1 := by
  haveI : NormedAlgebra ℚ A :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hexp : HasStrictFDerivAt NormedSpace.exp
      (ContinuousLinearEquiv.refl ℝ A :
        A →L[ℝ] A)
      (0 : A) := by
    convert @hasStrictFDerivAt_exp_zero ℝ A _ _ _ _ <;> rfl
  let e := hexp.toOpenPartialHomeomorph NormedSpace.exp
  have h0_src : (0 : A) ∈ e.source :=
    hexp.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr_pos, hr_sub⟩ : ∃ r > 0, Metric.ball 0 r ⊆ e.source := by
    rcases Metric.isOpen_iff.mp e.open_source 0 h0_src with ⟨r, hr, hr_sub⟩
    exact ⟨r, hr, hr_sub⟩
  set halfr := r / 2 with halfr_def
  have halfr_pos : 0 < halfr := by positivity
  have ball_sub : Metric.ball 0 halfr ⊆ e.source := by
    intro x hx; apply hr_sub
    rw [Metric.mem_ball] at hx ⊢; linarith
  set U := e '' (Metric.ball (0 : A) halfr) with U_def
  have hU_open : IsOpen U := by
    apply e.isOpen_image_of_subset_source (Metric.isOpen_ball) ball_sub
  have h1_U : (1 : A) ∈ U := by
    rw [U_def]; exact ⟨0, Metric.mem_ball_self halfr_pos,
      (hexp.toOpenPartialHomeomorph_coe ▸ NormedSpace.exp_zero)⟩
  refine ⟨U, hU_open.mem_nhds h1_U, ?_⟩
  intro X hX_pow
  obtain ⟨Y, hY_ball, hY_eq⟩ : ∃ Y ∈ Metric.ball (0 : A) halfr,
      e Y = X := by
    obtain ⟨Y, hY, hYe⟩ := hX_pow 1
    rw [pow_one] at hYe
    exact ⟨Y, hY, hYe⟩
  have hY_exp : NormedSpace.exp Y = X := by
    rwa [← hexp.toOpenPartialHomeomorph_coe]
  suffices hsmall : ∀ k : ℕ, k • Y ∈ Metric.ball (0 : A) halfr by
    by_contra hY_ne
    have hY_norm_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun h => by
      apply hY_ne; rw [← hY_exp, h, NormedSpace.exp_zero])
    obtain ⟨k, hk⟩ := exists_nat_gt (halfr / ‖Y‖)
    have hk_bound : halfr < k * ‖Y‖ := by
      rwa [div_lt_iff₀ hY_norm_pos] at hk
    have := Metric.mem_ball.mp (hsmall k)
    simp only [dist_zero_right] at this
    rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul] at this
    linarith
  intro k; induction k with
  | zero =>
    simp only [zero_smul]
    exact Metric.mem_ball.mpr (by simp [halfr_pos])
  | succ k ih =>
    obtain ⟨Z, hZ_ball, hZ_eq⟩ := hX_pow (k + 1)
    have hpow_exp : X ^ (k + 1) = NormedSpace.exp ((k + 1) • Y) := by
      rw [← hY_exp, ← NormedSpace.exp_nsmul]
    have hk_norm : (k : ℝ) * ‖Y‖ < halfr := by
      have h1 := Metric.mem_ball.mp ih
      rwa [dist_zero_right, RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul] at h1
    have hY_norm : ‖Y‖ < halfr := by
      rwa [Metric.mem_ball, dist_zero_right] at hY_ball
    have hsucc_src : (k + 1) • Y ∈ e.source := by
      apply hr_sub; rw [Metric.mem_ball, dist_zero_right]
      rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul, Nat.cast_succ, add_mul, one_mul]
      linarith
    have hZ_src : Z ∈ e.source := ball_sub hZ_ball
    have heq : e Z = e ((k + 1) • Y) := by
      rw [hZ_eq, hpow_exp, hexp.toOpenPartialHomeomorph_coe]
    have hinj := e.injOn hZ_src hsucc_src heq
    rw [← hinj]; exact hZ_ball

theorem noSmallSubgroups_of_faithful_hom
    {G A : Type*} [TopologicalSpace G] [Group G] [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (f : G →* A)
    (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥ := by
  obtain ⟨V, hV, htriv⟩ := exists_power_neighborhood A
  refine ⟨f ⁻¹' V, hf.continuousAt.preimage_mem_nhds (by simpa using hV), ?_⟩
  intro H hH
  apply le_antisymm ?_ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply hinj
  rw [map_one]
  apply htriv
  intro k
  have hk := hH (H.pow_mem hg k)
  simpa only [Set.mem_preimage, map_pow] using hk

example : ∃ U ∈ nhds (1 : ℝ), ∀ x : ℝ, (∀ k : ℕ, x ^ k ∈ U) → x = 1 :=
  exists_power_neighborhood ℝ

end PhysProof.RealBanachAlgebra

namespace PhysProof.Octonion

theorem noSmallSubgroups :
    ∃ U ∈ nhds (1 : Aut), ∀ H : Subgroup Aut, (H : Set Aut) ⊆ U → H = ⊥ := by
  let f : Aut →* (Space →L[ℝ] Space) :=
    (Units.coeHom (Space →L[ℝ] Space)).comp automorphismSubgroup.subtype
  have hf : Continuous f := Units.continuous_val.comp continuous_subtype_val
  have hinj : Function.Injective f := by
    intro g h heq
    exact Subtype.ext (Units.ext heq)
  exact RealBanachAlgebra.noSmallSubgroups_of_faithful_hom f hf hinj

end PhysProof.Octonion

assert_pure_kernel PhysProof.RealBanachAlgebra.exists_power_neighborhood
assert_pure_kernel PhysProof.RealBanachAlgebra.noSmallSubgroups_of_faithful_hom
assert_pure_kernel PhysProof.Octonion.noSmallSubgroups
