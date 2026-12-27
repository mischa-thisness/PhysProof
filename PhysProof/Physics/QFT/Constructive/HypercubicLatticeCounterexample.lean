import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.HypercubicLimitCounterexample
import PhysProof.Physics.QFT.Constructive.SchwartzLatticeRiemannSum
import Mathlib.Util.AssertNoSorry

/-! Hypercubic lattice counterexample — Invariant, uniformly bounded functions on pairs of lattice points whose continuum limit breaks rotations. They are not positive, so they are not correlators of a real lattice field. -/

open Filter Topology SchwartzMap MeasureTheory

noncomputable section

namespace PhysProof.Constructive.LatticeContinuum

variable {d : ℕ}

theorem rotatePoint_injective_apply (R : OrthogonalMatrix d) :
    Function.Injective (rotatePoint R) := by
  intro x y h
  have h1 := congrArg (rotatePoint R⁻¹) h
  rwa [← rotatePoint_mul, ← rotatePoint_mul, inv_mul_cancel, rotatePoint_one,
    rotatePoint_one] at h1

def inverseSpacing (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem inverseSpacing_pos (N : ℕ) : 0 < inverseSpacing N := by
  unfold inverseSpacing
  positivity

theorem inverseSpacing_le_one (N : ℕ) : inverseSpacing N ≤ 1 := by
  unfold inverseSpacing
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem tendsto_inverseSpacing : Tendsto inverseSpacing atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def latticeRiemann (d N : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] ℂ where
  toFun h := ∑' z : Fin d → ℤ, (inverseSpacing N : ℂ) ^ d * h (latticeVector (inverseSpacing N) z)
  map_add' h h' := by
    have hs := fun g => (hasSum_schwartz_lattice (d := d) (inverseSpacing_pos N)
      (inverseSpacing_le_one N) g).summable
    rw [← (hs h).tsum_add (hs h')]
    exact tsum_congr fun z => by rw [SchwartzMap.add_apply, mul_add]
  map_smul' c h := by
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun z => by rw [SchwartzMap.smul_apply, smul_eq_mul]; ring

def pairPull (v : EuclideanSpace ℝ (Fin d)) :
    NPointTest 2 d →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  compCLMOfAntilipschitz ℂ (pairPoint_hasTemperateGrowth v) (pairPoint_antilipschitz v)

theorem pairPull_apply (v x : EuclideanSpace ℝ (Fin d)) (f : NPointTest 2 d) :
    pairPull v f x = f (pairPoint v x) := rfl

def axisLatticeFunctional (d N : ℕ) : NPointTest 2 d →ₗ[ℂ] ℂ :=
  ∑ v ∈ unitLatticeVectors d, (latticeRiemann d N).comp (pairPull v).toLinearMap

theorem axisLatticeFunctional_apply (N : ℕ) (f : NPointTest 2 d) :
    axisLatticeFunctional d N f =
      ∑ v ∈ unitLatticeVectors d, latticeRiemann d N (pairPull v f) := by
  let ev : (NPointTest 2 d →ₗ[ℂ] ℂ) →+ ℂ :=
    { toFun := fun L => L f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev (fun v => (latticeRiemann d N).comp (pairPull v).toLinearMap)
    (unitLatticeVectors d)

open scoped Classical in
def axisWeight (N : ℕ) (v : EuclideanSpace ℝ (Fin d)) (x : Fin 2 → Fin d → ℤ) : ℂ :=
  if latticeVector 1 (x 1) = latticeVector 1 (x 0) + ((N : ℝ) + 1) • v then 1 else 0

def axisPairWeight (d N : ℕ) (x : Fin 2 → Fin d → ℤ) : ℂ :=
  ((N : ℂ) + 1) ^ d * ∑ v ∈ unitLatticeVectors d, axisWeight N v x

theorem latticeVector_add (a : ℝ) (x y : Fin d → ℤ) :
    latticeVector a (x + y) = latticeVector a x + latticeVector a y := by
  ext i
  simp only [PiLp.add_apply, latticeVector_apply, Pi.add_apply]
  push_cast
  ring

theorem axisPairWeight_translation (N : ℕ) (b : Fin d → ℤ) (x : Fin 2 → Fin d → ℤ) :
    axisPairWeight d N (fun k => x k + b) = axisPairWeight d N x := by
  unfold axisPairWeight
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold axisWeight
  refine if_congr ?_ rfl rfl
  rw [latticeVector_add, latticeVector_add, add_right_comm, add_left_inj]

theorem axisPairWeight_hypercubic (N : ℕ) (R : OrthogonalMatrix d) (hR : R ∈ hypercubicGroup d)
    (x y : Fin 2 → Fin d → ℤ)
    (hxy : ∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) :
    axisPairWeight d N y = axisPairWeight d N x := by
  unfold axisPairWeight
  congr 1
  symm
  refine Finset.sum_bij' (fun v _ => rotatePoint R v) (fun v _ => rotatePoint R⁻¹ v)
    (fun v hv => rotate_mem_unitLatticeVectors hR hv)
    (fun v hv => rotate_mem_unitLatticeVectors ((hypercubicGroup d).inv_mem hR) hv)
    (fun v _ => ?_) (fun v _ => ?_) (fun v _ => ?_)
  · rw [← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
  · rw [← rotatePoint_mul, mul_inv_cancel, rotatePoint_one]
  · unfold axisWeight
    refine if_congr ?_ rfl rfl
    rw [hxy, hxy, ← map_smul, ← map_add]
    exact (rotatePoint_injective_apply R).eq_iff.symm

theorem hasSum_axisWeight (N : ℕ) {v : EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i, ∃ m : ℤ, v i = m) (f : NPointTest 2 d) :
    HasSum (fun x : Fin 2 → Fin d → ℤ => (inverseSpacing N : ℂ) ^ d *
        (axisWeight N v x * f fun k => latticeVector (inverseSpacing N) (x k)))
      (latticeRiemann d N (pairPull v f)) := by
  choose m hm using hint
  let w : Fin d → ℤ := fun i => ((N : ℤ) + 1) * m i
  let j : (Fin d → ℤ) → Fin 2 → Fin d → ℤ := fun z k => if k = 0 then z else z + w
  have hj0 : ∀ z, j z 0 = z := fun z => if_pos rfl
  have hj1 : ∀ z, j z 1 = z + w := fun z => if_neg one_ne_zero
  have hw : latticeVector 1 w = ((N : ℝ) + 1) • v := by
    ext i
    rw [latticeVector_apply, PiLp.smul_apply, smul_eq_mul, hm]
    simp only [w]
    push_cast
    ring
  have hwa : latticeVector (inverseSpacing N) w = v := by
    ext i
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [latticeVector_apply, hm, inverseSpacing]
    simp only [w]
    push_cast
    field_simp
  have hinj : Function.Injective j := by
    intro z z' h
    have h1 := congrFun h 0
    rwa [hj0, hj0] at h1
  have hsum : HasSum (fun z : Fin d → ℤ => (inverseSpacing N : ℂ) ^ d *
      pairPull v f (latticeVector (inverseSpacing N) z)) (latticeRiemann d N (pairPull v f)) :=
    (hasSum_schwartz_lattice (inverseSpacing_pos N) (inverseSpacing_le_one N)
      (pairPull v f)).summable.hasSum
  refine (hinj.hasSum_iff ?_).1 (hsum.congr_fun fun z => ?_)
  · intro x hx
    have h1 : axisWeight N v x = 0 := by
      unfold axisWeight
      refine if_neg fun h => hx ⟨x 0, ?_⟩
      rw [← hw, ← latticeVector_add] at h
      have h2 := latticeVector_one_injective h
      funext k
      fin_cases k
      · exact hj0 _
      · exact (hj1 _).trans h2.symm
    rw [h1, zero_mul, mul_zero]
  · have h1 : axisWeight N v (j z) = 1 := by
      unfold axisWeight
      refine if_pos ?_
      rw [hj0, hj1, latticeVector_add, hw]
    have h2 : (fun k => latticeVector (inverseSpacing N) (j z k)) =
        pairPoint v (latticeVector (inverseSpacing N) z) := by
      funext k
      fin_cases k
      · change latticeVector (inverseSpacing N) (j z 0) = _
        rw [hj0]
        simp [pairPoint]
      · change latticeVector (inverseSpacing N) (j z 1) = _
        rw [hj1, latticeVector_add, hwa]
        simp [pairPoint]
    rw [Function.comp_apply, h1, h2, one_mul, pairPull_apply]

theorem axisLatticeFunctional_eq_smear (N : ℕ) (f : NPointTest 2 d) :
    axisLatticeFunctional d N f = latticeSmear 2 d (inverseSpacing N) (axisPairWeight d N) f := by
  have h := hasSum_sum fun v (hv : v ∈ unitLatticeVectors d) =>
    hasSum_axisWeight N ((mem_unitLatticeVectors v).1 hv).1 f
  rw [axisLatticeFunctional_apply, ← h.tsum_eq, latticeSmear, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hc : (inverseSpacing N : ℂ) * ((N : ℂ) + 1) = 1 := by
    unfold inverseSpacing
    push_cast
    field_simp
  have hp : (inverseSpacing N : ℂ) ^ (2 * d) * ((N : ℂ) + 1) ^ d = (inverseSpacing N : ℂ) ^ d := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, hc, one_pow, mul_one]
  rw [axisPairWeight, ← Finset.mul_sum, ← Finset.sum_mul, ← hp]
  ring

theorem riemannConstant_nonneg (d : ℕ) : 0 ≤ riemannConstant d := by
  unfold riemannConstant
  have h : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ (-((d : ℝ) + 1)) :=
    integral_nonneg fun x => by positivity
  positivity

theorem seminorm_sum_apply {V κ : Type*} [AddCommGroup V] [Module ℂ V] (s : Finset κ)
    (q : κ → Seminorm ℂ V) (f : V) : (∑ m ∈ s, q m) f = ∑ m ∈ s, q m f := by
  let ev : Seminorm ℂ V →+ ℝ :=
    { toFun := fun L => L f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev q s

theorem continuous_seminorm_sum {V κ : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (s : Finset κ) (q : κ → Seminorm ℂ V) (h : ∀ m ∈ s, Continuous (q m)) :
    Continuous (∑ m ∈ s, q m : Seminorm ℂ V) := by
  have h1 : (⇑(∑ m ∈ s, q m) : V → ℝ) = fun f => ∑ m ∈ s, q m f :=
    funext (seminorm_sum_apply s q)
  rw [h1]
  exact continuous_finsetSum _ h

theorem riemannSeminorm_continuous (d : ℕ) : Continuous (riemannSeminorm d) :=
  Seminorm.continuous_of_le (q := ∑ m ∈ Finset.Iic (d + 1, 0),
    schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ m)
    (continuous_seminorm_sum _ _ fun m _ => SchwartzMap.continuous_seminorm m.1 m.2)
    (Seminorm.finset_sup_le_sum _ _)

def axisSeminorm (d : ℕ) : Seminorm ℂ (NPointTest 2 d) :=
  ∑ v ∈ unitLatticeVectors d,
    Real.toNNReal (riemannConstant d) •
      (riemannSeminorm d).comp (pairPull v).toLinearMap

theorem axisSeminorm_apply (f : NPointTest 2 d) : axisSeminorm d f =
    ∑ v ∈ unitLatticeVectors d, riemannConstant d * riemannSeminorm d (pairPull v f) := by
  unfold axisSeminorm
  rw [seminorm_sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : (Real.toNNReal (riemannConstant d) : ℝ) = riemannConstant d :=
    Real.coe_toNNReal _ (riemannConstant_nonneg d)
  rw [← h]
  simp only [Real.toNNReal_coe]
  rfl

theorem axisSeminorm_continuous (d : ℕ) : Continuous (axisSeminorm d) := by
  have h : (⇑(axisSeminorm d) : NPointTest 2 d → ℝ) = _ := funext axisSeminorm_apply
  rw [h]
  exact continuous_finsetSum _ fun v _ =>
    continuous_const.mul ((riemannSeminorm_continuous d).comp (pairPull v).continuous)

theorem axisLatticeFunctional_bound (N : ℕ) (f : NPointTest 2 d) :
    ‖axisLatticeFunctional d N f‖ ≤ axisSeminorm d f := by
  rw [axisLatticeFunctional_apply, axisSeminorm_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    schwartz_lattice_sum_uniform_bound (inverseSpacing_pos N) (inverseSpacing_le_one N) _)

theorem axisLatticeFunctional_tendsto (f : NPointTest 2 d) :
    Tendsto (fun N => axisLatticeFunctional d N f) atTop (𝓝 (axisPairFunctional d f)) := by
  simp only [axisLatticeFunctional_apply, axisPairFunctional_apply]
  exact tendsto_finsetSum _ fun v _ => schwartz_lattice_sum_tendsto_integral tendsto_inverseSpacing
    (Eventually.of_forall inverseSpacing_pos) (pairPull v f)

theorem invariant_lattice_function_limit_not_euclidean {i j : Fin d} (hij : i ≠ j) :
    ∃ (a : ℕ → ℝ) (G : ℕ → (Fin 2 → Fin d → ℤ) → ℂ) (T : ℕ → NPointTest 2 d →ₗ[ℂ] ℂ)
      (p : Seminorm ℂ (NPointTest 2 d)) (S : NPointTest 2 d → ℂ),
      Tendsto a atTop (𝓝 0) ∧ (∀ N, 0 < a N) ∧
      (∀ N f, T N f = latticeSmear 2 d (a N) (G N) f) ∧
      (∀ N (b : Fin d → ℤ) x, G N (fun k => x k + b) = G N x) ∧
      (∀ N, ∀ R ∈ hypercubicGroup d, ∀ x y : Fin 2 → Fin d → ℤ,
        (∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) → G N y = G N x) ∧
      Continuous p ∧ (∀ N f, ‖T N f‖ ≤ p f) ∧
      (∀ f, Tendsto (fun N => T N f) atTop (𝓝 (S f))) ∧
      IsTranslationInvariant S ∧ IsHypercubicInvariant S ∧ ¬ IsEuclideanInvariant S :=
  ⟨inverseSpacing, axisPairWeight d, axisLatticeFunctional d, axisSeminorm d, axisPairFunctional d,
    tendsto_inverseSpacing, inverseSpacing_pos, axisLatticeFunctional_eq_smear,
    axisPairWeight_translation, axisPairWeight_hypercubic, axisSeminorm_continuous d,
    axisLatticeFunctional_bound, axisLatticeFunctional_tendsto,
    axisPairFunctional_translation_invariant, axisPairFunctional_hypercubic_invariant,
    axisPairFunctional_not_euclidean hij⟩

assert_no_sorry invariant_lattice_function_limit_not_euclidean
assert_pure_kernel invariant_lattice_function_limit_not_euclidean

end PhysProof.Constructive.LatticeContinuum
