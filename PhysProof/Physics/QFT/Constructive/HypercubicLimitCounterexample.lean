import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.LatticeContinuumSymmetry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Util.AssertNoSorry

/-! Hypercubic limit counterexample — A functional on two-point test functions, translation and hypercubic but not rotation invariant. The sequence is constant and the functional not positive, so it is not a field theory. -/

open Filter Topology SchwartzMap MeasureTheory

namespace PhysProof.Constructive.LatticeContinuum

variable {d : ℕ}

def pairPoint (v x : EuclideanSpace ℝ (Fin d)) : Configuration 2 d :=
  fun k => x + if k = 0 then 0 else v

theorem pairPoint_hasTemperateGrowth (v : EuclideanSpace ℝ (Fin d)) :
    (pairPoint v).HasTemperateGrowth := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) => fun _ : Fin 2 => x).HasTemperateGrowth :=
    (ContinuousLinearMap.pi fun _ : Fin 2 =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  exact h1.add (Function.HasTemperateGrowth.const
    (fun k : Fin 2 => if k = 0 then (0 : EuclideanSpace ℝ (Fin d)) else v))

theorem pairPoint_antilipschitz (v : EuclideanSpace ℝ (Fin d)) :
    AntilipschitzWith 1 (pairPoint v) := by
  intro x y
  rw [ENNReal.coe_one, one_mul]
  have h := edist_le_pi_edist (pairPoint v x) (pairPoint v y) 0
  simpa [pairPoint] using h

noncomputable def pairFunctional (v : EuclideanSpace ℝ (Fin d)) : NPointTest 2 d →L[ℂ] ℂ :=
  (integralCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d)))).comp
    (compCLMOfAntilipschitz ℂ (pairPoint_hasTemperateGrowth v) (pairPoint_antilipschitz v))

theorem pairFunctional_apply (v : EuclideanSpace ℝ (Fin d)) (f : NPointTest 2 d) :
    pairFunctional v f = ∫ x, f (pairPoint v x) := rfl

theorem pairFunctional_translate (v b : EuclideanSpace ℝ (Fin d)) (f : NPointTest 2 d) :
    pairFunctional v (translateTest 2 b f) = pairFunctional v f := by
  rw [pairFunctional_apply, pairFunctional_apply,
    ← integral_sub_right_eq_self (fun x => f (pairPoint v x)) b]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [translateTest_apply]
  congr 1
  funext k
  simp only [pairPoint]
  abel

theorem pairFunctional_rotate (v : EuclideanSpace ℝ (Fin d)) (R : OrthogonalMatrix d)
    (f : NPointTest 2 d) :
    pairFunctional v (rotateTest 2 R f) = pairFunctional (rotatePoint R v) f := by
  rw [pairFunctional_apply, pairFunctional_apply]
  have h := (rotationIsometry R).measurePreserving.integral_comp
    (rotationIsometry R).toHomeomorph.measurableEmbedding
    (fun x => f (pairPoint (rotatePoint R v) x))
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rotateTest_apply]
  congr 1
  funext k
  have hx : (rotationIsometry R) x = rotatePoint R x := rfl
  simp only [pairPoint, map_add, hx]
  split_ifs <;> simp

def IsUnitLatticeVector (v : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ∃ m : ℤ, v i = m) ∧ ‖v‖ = 1

theorem finite_unitLatticeVectors (d : ℕ) :
    {v : EuclideanSpace ℝ (Fin d) | IsUnitLatticeVector v}.Finite := by
  refine ((Set.finite_Icc (-1 : Fin d → ℤ) 1).image (latticeVector 1)).subset ?_
  rintro v ⟨hv, hn⟩
  choose m hm using hv
  refine ⟨m, ?_, ?_⟩
  · have hb : ∀ i, |m i| ≤ 1 := by
      intro i
      have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
      rw [hm, hn, Real.norm_eq_abs] at h1
      exact_mod_cast h1
    exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
  · ext i
    rw [latticeVector_apply, one_mul, hm]

noncomputable def unitLatticeVectors (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (finite_unitLatticeVectors d).toFinset

theorem mem_unitLatticeVectors (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ unitLatticeVectors d ↔ IsUnitLatticeVector v := by
  simp [unitLatticeVectors]

theorem rotate_mem_unitLatticeVectors {R : OrthogonalMatrix d} (hR : R ∈ hypercubicGroup d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ unitLatticeVectors d) :
    rotatePoint R v ∈ unitLatticeVectors d := by
  rw [mem_unitLatticeVectors] at hv ⊢
  obtain ⟨hv, hn⟩ := hv
  refine ⟨fun i => ?_, by rw [rotatePoint_norm, hn]⟩
  choose m hm using hR
  choose q hq using hv
  refine ⟨∑ j, m i j * q j, ?_⟩
  rw [rotatePoint_apply]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [hm, hq]

noncomputable def axisPairFunctional (d : ℕ) : NPointTest 2 d →L[ℂ] ℂ :=
  ∑ v ∈ unitLatticeVectors d, pairFunctional v

theorem axisPairFunctional_apply (f : NPointTest 2 d) :
    axisPairFunctional d f = ∑ v ∈ unitLatticeVectors d, pairFunctional v f := by
  let ev : (NPointTest 2 d →L[ℂ] ℂ) →+ ℂ :=
    { toFun := fun L => L f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev pairFunctional (unitLatticeVectors d)

theorem axisPairFunctional_translation_invariant :
    IsTranslationInvariant (axisPairFunctional d) := by
  intro b f
  simp only [axisPairFunctional_apply, pairFunctional_translate]

theorem axisPairFunctional_hypercubic_invariant :
    IsHypercubicInvariant (axisPairFunctional d) := by
  intro R hR f
  simp only [axisPairFunctional_apply, pairFunctional_rotate]
  refine Finset.sum_bij' (fun v _ => rotatePoint R v) (fun v _ => rotatePoint R⁻¹ v)
    (fun v hv => rotate_mem_unitLatticeVectors hR hv)
    (fun v hv => rotate_mem_unitLatticeVectors ((hypercubicGroup d).inv_mem hR) hv)
    (fun v _ => ?_) (fun v _ => ?_) (fun v _ => rfl)
  · rw [← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
  · rw [← rotatePoint_mul, mul_inv_cancel, rotatePoint_one]

theorem exists_separating_test (u : EuclideanSpace ℝ (Fin d)) (hu : u ∉ unitLatticeVectors d) :
    ∃ f : NPointTest 2 d, 0 < (pairFunctional u f).re ∧ (∀ v, 0 ≤ (pairFunctional v f).re) ∧
      ∀ v ∈ unitLatticeVectors d, pairFunctional v f = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((unitLatticeVectors d).finite_toSet.isClosed.isOpen_compl) u (by simpa using hu)
  let B : ContDiffBump (pairPoint u 0) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  have hcs : HasCompactSupport fun x => (B x : ℂ) :=
    B.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let f : NPointTest 2 d := hcs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp B.contDiff)
  have hf : ∀ x, f x = (B x : ℂ) := fun _ => rfl
  have hval : ∀ v, pairFunctional v f = ((∫ x, B (pairPoint v x) : ℝ) : ℂ) := by
    intro v
    rw [pairFunctional_apply, ← integral_complex_ofReal]
    rfl
  have hcont : ∀ v : EuclideanSpace ℝ (Fin d), Continuous (pairPoint v) := by
    intro v
    unfold pairPoint
    fun_prop
  refine ⟨f, ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [hval, Complex.ofReal_re]
    have hint : Integrable fun x => B (pairPoint u x) := by
      have h1 : Integrable fun x => f (pairPoint u x) :=
        (compCLMOfAntilipschitz ℂ (pairPoint_hasTemperateGrowth u)
          (pairPoint_antilipschitz u) f).integrable
      simpa [hf] using h1.re
    rw [integral_pos_iff_support_of_nonneg (fun x => B.nonneg) hint]
    have hopen : IsOpen (Function.support fun x => B (pairPoint u x)) :=
      (B.continuous.comp (hcont u)).isOpen_support
    refine hopen.measure_pos _ ⟨0, ?_⟩
    exact (B.pos_of_mem_ball (Metric.mem_ball_self B.rOut_pos)).ne'
  · rw [hval, Complex.ofReal_re]
    exact integral_nonneg fun x => B.nonneg
  · rw [hval]
    have hz : ∀ x, B (pairPoint v x) = 0 := by
      intro x
      refine B.zero_of_le_dist ?_
      by_contra hlt
      rw [not_le] at hlt
      have hlt' : dist (pairPoint v x) (pairPoint u 0) < δ / 4 := hlt
      have h0 := (dist_le_pi_dist (pairPoint v x) (pairPoint u 0) 0).trans_lt hlt'
      have h1 := (dist_le_pi_dist (pairPoint v x) (pairPoint u 0) 1).trans_lt hlt'
      have e0 : dist (pairPoint v x 0) (pairPoint u 0 0) = ‖x‖ := by
        simp [pairPoint]
      have e1 : dist (pairPoint v x 1) (pairPoint u 0 1) = ‖x + (v - u)‖ := by
        simp [pairPoint, dist_eq_norm, add_sub_assoc]
      rw [e0] at h0
      rw [e1] at h1
      have h2 : ‖v - u‖ ≤ ‖x + (v - u)‖ + ‖x‖ := by
        simpa using norm_sub_le (x + (v - u)) x
      have h3 : v ∈ Metric.ball u δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      exact hball h3 (by simpa using hv)
    simp [hz]

theorem axisPairFunctional_not_rotation_invariant {i j : Fin d} (hij : i ≠ j) {θ : ℝ}
    (hθ : ∀ m : ℤ, Real.cos θ ≠ m) : ∃ f : NPointTest 2 d,
      axisPairFunctional d (rotateTest 2 (planeRotation hij θ) f) ≠ axisPairFunctional d f := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 with he
  have hemem : e ∈ unitLatticeVectors d := by
    rw [mem_unitLatticeVectors]
    refine ⟨fun k => ⟨if k = i then 1 else 0, ?_⟩, by simp [he]⟩
    rw [he, PiLp.single_apply]
    split_ifs <;> simp
  have hu : rotatePoint (planeRotation hij θ) e ∉ unitLatticeVectors d := by
    rw [mem_unitLatticeVectors]
    rintro ⟨h, -⟩
    obtain ⟨m, hm⟩ := h i
    rw [planeRotation_apply, if_pos rfl] at hm
    refine hθ m ?_
    rw [← hm]
    simp [he, hij.symm]
  obtain ⟨f, hpos, hnn, hzero⟩ := exists_separating_test _ hu
  refine ⟨f, fun h => ?_⟩
  rw [axisPairFunctional_apply, axisPairFunctional_apply, Finset.sum_eq_zero hzero] at h
  have h1 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h1
  simp only [pairFunctional_rotate] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn _).1 h1 e hemem
  exact hpos.ne' h2

theorem axisPairFunctional_not_euclidean {i j : Fin d} (hij : i ≠ j) :
    ¬ IsEuclideanInvariant (axisPairFunctional d) := by
  intro h
  have hcos : ∀ m : ℤ, Real.cos (Real.pi / 3) ≠ m := by
    intro m hm
    rw [Real.cos_pi_div_three] at hm
    have h2 : (1 : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast
      linarith
    have h3 : (1 : ℤ) = 2 * m := by exact_mod_cast h2
    omega
  obtain ⟨f, hf⟩ := axisPairFunctional_not_rotation_invariant hij hcos
  refine hf ?_
  have h1 := h (planeRotation hij (Real.pi / 3)) 0 f
  rwa [axisPairFunctional_translation_invariant] at h1

noncomputable def functionalSeminorm {n : ℕ} (L : NPointTest n d →L[ℂ] ℂ) :
    Seminorm ℂ (NPointTest n d) := (normSeminorm ℂ ℂ).comp L.toLinearMap

theorem functionalSeminorm_apply {n : ℕ} (L : NPointTest n d →L[ℂ] ℂ) (f : NPointTest n d) :
    functionalSeminorm L f = ‖L f‖ := rfl

theorem functionalSeminorm_continuous {n : ℕ} (L : NPointTest n d →L[ℂ] ℂ) :
    Continuous (functionalSeminorm L) := L.continuous.norm

theorem continuum_limit_not_euclidean_without_rotation_input {i j : Fin d} (hij : i ≠ j) :
    ∃ (T : ℕ → NPointTest 2 d →ₗ[ℂ] ℂ) (S : NPointTest 2 d → ℂ)
      (p : Seminorm ℂ (NPointTest 2 d)), Continuous p ∧ (∀ N f, ‖T N f‖ ≤ p f) ∧
      (∀ N : ℕ, IsLatticeTranslationInvariant (1 / ((N : ℝ) + 1)) (T N)) ∧
      (∀ N, IsHypercubicInvariant (T N)) ∧
      (∀ f, Tendsto (fun N => T N f) atTop (𝓝 (S f))) ∧
      IsTranslationInvariant S ∧ IsHypercubicInvariant S ∧ ¬ IsEuclideanInvariant S :=
  ⟨fun _ => (axisPairFunctional d).toLinearMap, axisPairFunctional d,
    functionalSeminorm (axisPairFunctional d), functionalSeminorm_continuous _,
    fun _ _ => le_rfl, fun _ b f => axisPairFunctional_translation_invariant _ f,
    fun _ => axisPairFunctional_hypercubic_invariant, fun _ => tendsto_const_nhds,
    axisPairFunctional_translation_invariant, axisPairFunctional_hypercubic_invariant,
    axisPairFunctional_not_euclidean hij⟩

assert_no_sorry continuum_limit_not_euclidean_without_rotation_input
assert_pure_kernel continuum_limit_not_euclidean_without_rotation_input

end PhysProof.Constructive.LatticeContinuum
