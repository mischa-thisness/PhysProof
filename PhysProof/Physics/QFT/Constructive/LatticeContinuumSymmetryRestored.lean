import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.HypercubicLimitCounterexample
import PhysProof.Physics.QFT.Constructive.SymmetryRecovery
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Util.AssertNoSorry

/-! Rotation symmetry restored at the OS1 rate — An assumed η² log(1/η) bound on breaking one irrational rotation gives E(d) in the limit. An artificial continuum family, not a lattice model, shows the hypotheses are consistent. -/

open Filter Topology SchwartzMap MeasureTheory

namespace PhysProof.Constructive.LatticeContinuum

variable {n d : ℕ} {ι : Type*} {l : Filter ι}

theorem tendsto_os1VanishingRate {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < a i) : Tendsto (fun i => os1VanishingRate (a i)) l (𝓝 0) := by
  have hlt : ∀ᶠ i in l, a i < 1 := ha.eventually_lt_const one_pos
  have hpow : Tendsto (fun i => 2 * a i ^ ((3 : ℝ) / 2)) l (𝓝 0) := by
    have h1 := (ha.rpow_const (p := (3 : ℝ) / 2) (Or.inr (by norm_num))).const_mul 2
    rwa [Real.zero_rpow (by norm_num), mul_zero] at h1
  refine squeeze_zero' ?_ ?_ hpow
  · filter_upwards [hpos, hlt] with i h0 h1
    exact os1VanishingRate_nonneg h0 h1
  · filter_upwards [hpos, hlt] with i h0 h1
    exact os1VanishingRate_quantitative h0 h1

theorem continuum_limit_euclidean_of_os1_rate [l.NeBot]
    {T : ι → NPointTest n d →ₗ[ℂ] ℂ} {S : NPointTest n d → ℂ}
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < a i)
    (p : Seminorm ℂ (NPointTest n d)) (hp : Continuous p)
    (hbound : ∀ᶠ i in l, ∀ f, ‖T i f‖ ≤ p f)
    (htrans : ∀ᶠ i in l, IsLatticeTranslationInvariant (a i) (T i))
    (hcube : ∀ᶠ i in l, IsHypercubicInvariant (T i))
    {j k : Fin d} (hjk : j ≠ k) {θ : ℝ} (hθ : Irrational (θ / (2 * Real.pi)))
    (hbreak : ∀ f, ∃ C : ℝ, ∀ᶠ i in l,
      ‖T i (rotateTest n (planeRotation hjk θ) f) - T i f‖ ≤ C * os1VanishingRate (a i))
    (hlim : ∀ f, Tendsto (fun i => T i f) l (𝓝 (S f))) : IsEuclideanInvariant S :=
  continuum_limit_euclidean_of_one_rotation_restored ha (hpos.mono fun _ h => h.ne') p hp hbound
    htrans hcube hjk hθ (tendsto_os1VanishingRate ha hpos) hbreak hlim

theorem configurationVolume_isAddHaarMeasure (n d : ℕ) :
    (volume : Measure (Configuration n d)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi fun _ : Fin n =>
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).IsAddHaarMeasure

theorem configurationVolume_hasTemperateGrowth (n d : ℕ) :
    (volume : Measure (Configuration n d)).HasTemperateGrowth :=
  haveI := configurationVolume_isAddHaarMeasure n d
  haveI : BorelSpace (Configuration n d) := inferInstance
  Measure.IsAddHaarMeasure.instHasTemperateGrowth

noncomputable def volumeFunctional (n d : ℕ) : NPointTest n d →L[ℂ] ℂ :=
  haveI := configurationVolume_hasTemperateGrowth n d
  integralCLM ℂ (volume : Measure (Configuration n d))

theorem volumeFunctional_apply (f : NPointTest n d) : volumeFunctional n d f = ∫ x, f x := rfl

theorem volumeFunctional_translate (b : EuclideanSpace ℝ (Fin d)) (f : NPointTest n d) :
    volumeFunctional n d (translateTest n b f) = volumeFunctional n d f :=
  haveI := configurationVolume_isAddHaarMeasure n d
  integral_sub_right_eq_self (fun x => f x) (fun _ : Fin n => b)

theorem volumeFunctional_rotate (R : OrthogonalMatrix d) (f : NPointTest n d) :
    volumeFunctional n d (rotateTest n R f) = volumeFunctional n d f := by
  have h1 : MeasurePreserving (rotateConfiguration n R) (volume : Measure (Configuration n d))
      volume :=
    volume_preserving_pi fun _ : Fin n => (rotationIsometry R).measurePreserving
  exact h1.integral_comp (rotateConfiguration n R).toHomeomorph.measurableEmbedding fun x => f x

theorem volumeFunctional_ne_zero (n d : ℕ) : ∃ f, volumeFunctional n d f ≠ 0 := by
  let B : ContDiffBump (0 : Configuration n d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hcs : HasCompactSupport fun x => (B x : ℂ) :=
    B.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let f : NPointTest n d := hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff)
  refine ⟨f, ?_⟩
  have hval : volumeFunctional n d f = ((∫ x, B x : ℝ) : ℂ) := by
    rw [volumeFunctional_apply, ← integral_complex_ofReal]
    rfl
  haveI := configurationVolume_isAddHaarMeasure n d
  rw [hval, Complex.ofReal_ne_zero]
  exact B.integral_pos.ne'

noncomputable def exampleSpacing (N : ℕ) : ℝ := 1 / ((N : ℝ) + 2)

theorem exampleSpacing_pos (N : ℕ) : 0 < exampleSpacing N := by
  unfold exampleSpacing
  positivity

theorem exampleSpacing_lt_one (N : ℕ) : exampleSpacing N < 1 := by
  unfold exampleSpacing
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem tendsto_exampleSpacing : Tendsto exampleSpacing atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, exampleSpacing]
  push_cast
  congr 1
  ring

theorem os1VanishingRate_exampleSpacing_pos (N : ℕ) :
    0 < os1VanishingRate (exampleSpacing N) := by
  unfold os1VanishingRate
  have h1 : 1 < (exampleSpacing N)⁻¹ :=
    (one_lt_inv₀ (exampleSpacing_pos N)).2 (exampleSpacing_lt_one N)
  exact mul_pos (pow_pos (exampleSpacing_pos N) 2) (abs_pos.2 (Real.log_pos h1).ne')

noncomputable def brokenFamily (d N : ℕ) : NPointTest 2 d →L[ℂ] ℂ :=
  volumeFunctional 2 d + (os1VanishingRate (exampleSpacing N) : ℂ) • axisPairFunctional d

theorem brokenFamily_apply (N : ℕ) (f : NPointTest 2 d) : brokenFamily d N f =
    volumeFunctional 2 d f + os1VanishingRate (exampleSpacing N) * axisPairFunctional d f := rfl

theorem brokenFamily_rotate_sub (N : ℕ) (R : OrthogonalMatrix d) (f : NPointTest 2 d) :
    brokenFamily d N (rotateTest 2 R f) - brokenFamily d N f =
      os1VanishingRate (exampleSpacing N) *
        (axisPairFunctional d (rotateTest 2 R f) - axisPairFunctional d f) := by
  rw [brokenFamily_apply, brokenFamily_apply, volumeFunctional_rotate]
  ring

theorem os1_rate_hypotheses_satisfiable {j k : Fin d} (hjk : j ≠ k) :
    ∃ (T : ℕ → NPointTest 2 d →ₗ[ℂ] ℂ) (S : NPointTest 2 d → ℂ) (a : ℕ → ℝ)
      (p : Seminorm ℂ (NPointTest 2 d)) (θ : ℝ), Tendsto a atTop (𝓝 0) ∧ (∀ N, 0 < a N) ∧
      Continuous p ∧ (∀ N f, ‖T N f‖ ≤ p f) ∧
      (∀ N, IsLatticeTranslationInvariant (a N) (T N)) ∧ (∀ N, IsHypercubicInvariant (T N)) ∧
      Irrational (θ / (2 * Real.pi)) ∧
      (∀ f, ∃ C : ℝ, ∀ N,
        ‖T N (rotateTest 2 (planeRotation hjk θ) f) - T N f‖ ≤ C * os1VanishingRate (a N)) ∧
      (∀ f, Tendsto (fun N => T N f) atTop (𝓝 (S f))) ∧
      (∀ N, ¬ IsEuclideanInvariant (T N)) ∧ IsEuclideanInvariant S ∧ ∃ f, S f ≠ 0 := by
  have hrate := tendsto_os1VanishingRate tendsto_exampleSpacing
    (Eventually.of_forall exampleSpacing_pos)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨fun N => (brokenFamily d N).toLinearMap, volumeFunctional 2 d, exampleSpacing,
    functionalSeminorm (volumeFunctional 2 d) + functionalSeminorm (axisPairFunctional d),
    √2 * (2 * Real.pi), tendsto_exampleSpacing, exampleSpacing_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, volumeFunctional_ne_zero 2 d⟩
  · exact (functionalSeminorm_continuous _).add (functionalSeminorm_continuous _)
  · intro N f
    change ‖brokenFamily d N f‖ ≤ ‖volumeFunctional 2 d f‖ + ‖axisPairFunctional d f‖
    rw [brokenFamily_apply]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (os1VanishingRate_exampleSpacing_pos N)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (os1VanishingRate_bound (exampleSpacing_pos N) (exampleSpacing_lt_one N)).le
  · intro N b f
    change brokenFamily d N _ = brokenFamily d N _
    rw [brokenFamily_apply, brokenFamily_apply, volumeFunctional_translate,
      axisPairFunctional_translation_invariant]
  · intro N R hR f
    change brokenFamily d N _ = brokenFamily d N _
    rw [brokenFamily_apply, brokenFamily_apply, volumeFunctional_rotate,
      axisPairFunctional_hypercubic_invariant R hR]
  · rw [mul_div_cancel_right₀ _ hπ]
    exact irrational_sqrt_two
  · intro f
    refine ⟨‖axisPairFunctional d (rotateTest 2 (planeRotation hjk (√2 * (2 * Real.pi))) f) -
      axisPairFunctional d f‖, fun N => ?_⟩
    change ‖brokenFamily d N _ - brokenFamily d N _‖ ≤ _
    rw [brokenFamily_rotate_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (os1VanishingRate_exampleSpacing_pos N), mul_comm]
  · intro f
    change Tendsto (fun N => brokenFamily d N f) atTop _
    simp only [brokenFamily_apply]
    have h1 : Tendsto (fun N => ((os1VanishingRate (exampleSpacing N) : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto 0).comp hrate
    simpa using (h1.mul_const (axisPairFunctional d f)).const_add (volumeFunctional 2 d f)
  · intro N h
    refine axisPairFunctional_not_euclidean hjk fun R b f => ?_
    have h1 := h R b f
    change brokenFamily d N _ = brokenFamily d N _ at h1
    rw [brokenFamily_apply, brokenFamily_apply, volumeFunctional_translate,
      volumeFunctional_rotate] at h1
    exact mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (os1VanishingRate_exampleSpacing_pos N).ne') (add_left_cancel h1)
  · intro R b f
    rw [volumeFunctional_translate, volumeFunctional_rotate]

assert_no_sorry continuum_limit_euclidean_of_os1_rate
assert_no_sorry os1_rate_hypotheses_satisfiable
assert_pure_kernel continuum_limit_euclidean_of_os1_rate
assert_pure_kernel os1_rate_hypotheses_satisfiable

end PhysProof.Constructive.LatticeContinuum
