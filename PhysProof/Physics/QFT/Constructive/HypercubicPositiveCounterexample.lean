import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.HypercubicLatticeCounterexample
import Mathlib.Util.AssertNoSorry

/-! Positive hypercubic counterexample — Symmetric positive semidefinite lattice covariances, invariant and uniformly bounded, whose continuum limit breaks rotations. They are not reflection positive (checked by hand, not proved here). -/

open Filter Topology SchwartzMap MeasureTheory

noncomputable section

namespace PhysProof.Constructive.LatticeContinuum

variable {d : ℕ}

open scoped Classical in
def shiftIndicator (N : ℕ) (v : EuclideanSpace ℝ (Fin d)) (x y : Fin d → ℤ) : ℝ :=
  if latticeVector 1 y = latticeVector 1 x + ((N : ℝ) + 1) • v then 1 else 0

def positiveCovariance (d N : ℕ) (x y : Fin d → ℤ) : ℝ :=
  ((N : ℝ) + 1) ^ d * ∑ v ∈ unitLatticeVectors d,
    (shiftIndicator N v x y + shiftIndicator N 0 x y)

theorem shiftIndicator_nonneg (N : ℕ) (v : EuclideanSpace ℝ (Fin d)) (x y : Fin d → ℤ) :
    0 ≤ shiftIndicator N v x y := by
  unfold shiftIndicator
  split_ifs <;> norm_num

theorem shiftIndicator_swap (N : ℕ) (v : EuclideanSpace ℝ (Fin d)) (x y : Fin d → ℤ) :
    shiftIndicator N v y x = shiftIndicator N (-v) x y := by
  unfold shiftIndicator
  refine if_congr ?_ rfl rfl
  rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact eq_comm

theorem neg_mem_unitLatticeVectors {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ unitLatticeVectors d) : -v ∈ unitLatticeVectors d := by
  rw [mem_unitLatticeVectors] at hv ⊢
  obtain ⟨h, hn⟩ := hv
  refine ⟨fun i => ?_, by rw [norm_neg, hn]⟩
  obtain ⟨m, hm⟩ := h i
  exact ⟨-m, by rw [PiLp.neg_apply, hm]; push_cast; ring⟩

theorem positiveCovariance_symm (N : ℕ) (x y : Fin d → ℤ) :
    positiveCovariance d N x y = positiveCovariance d N y x := by
  unfold positiveCovariance
  congr 1
  refine Finset.sum_bij' (fun v _ => -v) (fun v _ => -v)
    (fun v hv => neg_mem_unitLatticeVectors hv) (fun v hv => neg_mem_unitLatticeVectors hv)
    (fun v _ => neg_neg v) (fun v _ => neg_neg v) (fun v _ => ?_)
  rw [shiftIndicator_swap N (-v) x y, neg_neg, shiftIndicator_swap N 0 x y, neg_zero]

theorem sum_shiftIndicator_right_le_one (N : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : ∑ y ∈ s, shiftIndicator N v x y ≤ 1 := by
  classical
  have h : ∑ y ∈ s, shiftIndicator N v x y =
      ((s.filter fun y => latticeVector 1 y =
        latticeVector 1 x + ((N : ℝ) + 1) • v).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold shiftIndicator
    split_ifs <;> rfl
  rw [h]
  have hc : (s.filter fun y => latticeVector 1 y =
      latticeVector 1 x + ((N : ℝ) + 1) • v).card ≤ 1 := by
    refine Finset.card_le_one.2 fun y hy z hz => latticeVector_one_injective ?_
    rw [(Finset.mem_filter.1 hy).2, (Finset.mem_filter.1 hz).2]
  exact_mod_cast hc

theorem sum_shiftIndicator_left_le_one (N : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : ∑ x ∈ s, shiftIndicator N v x y ≤ 1 := by
  have h := sum_shiftIndicator_right_le_one N (-v) s y
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) h
  exact shiftIndicator_swap N v y x

theorem shiftIndicator_zero_self (N : ℕ) (x : Fin d → ℤ) : shiftIndicator N 0 x x = 1 := by
  unfold shiftIndicator
  exact if_pos (by rw [smul_zero, add_zero])

theorem shift_form_ge (N : ℕ) (v : EuclideanSpace ℝ (Fin d)) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) :
    -∑ x ∈ s, c x ^ 2 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * shiftIndicator N v x y := by
  have h1 : ∑ x ∈ s, ∑ y ∈ s, c x ^ 2 * shiftIndicator N v x y ≤ ∑ x ∈ s, c x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum_shiftIndicator_right_le_one N v s x)
  have h2 : ∑ x ∈ s, ∑ y ∈ s, c y ^ 2 * shiftIndicator N v x y ≤ ∑ x ∈ s, c x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (sum_shiftIndicator_left_le_one N v s y)
  have h3 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (c x + c y) ^ 2 * shiftIndicator N v x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (sq_nonneg _) (shiftIndicator_nonneg N v x y)
  have h4 : ∑ x ∈ s, ∑ y ∈ s, (c x + c y) ^ 2 * shiftIndicator N v x y =
      ∑ x ∈ s, ∑ y ∈ s, c x ^ 2 * shiftIndicator N v x y +
      ∑ x ∈ s, ∑ y ∈ s, c y ^ 2 * shiftIndicator N v x y +
      2 * ∑ x ∈ s, ∑ y ∈ s, c x * c y * shiftIndicator N v x y := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  linarith

theorem diagonal_form_eq (N : ℕ) (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, c x * c y * shiftIndicator N 0 x y = ∑ x ∈ s, c x ^ 2 := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem x hx fun y _ hyx => ?_]
  · rw [shiftIndicator_zero_self]
    ring
  · have h : shiftIndicator N 0 x y = 0 := by
      unfold shiftIndicator
      refine if_neg fun h => hyx (latticeVector_one_injective ?_)
      rwa [smul_zero, add_zero] at h
    rw [h, mul_zero]

theorem positiveCovariance_posSemidef (N : ℕ) (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * positiveCovariance d N x y := by
  have h : ∑ x ∈ s, ∑ y ∈ s, c x * c y * positiveCovariance d N x y =
      ((N : ℝ) + 1) ^ d * ∑ v ∈ unitLatticeVectors d,
        (∑ x ∈ s, ∑ y ∈ s, c x * c y * shiftIndicator N v x y +
          ∑ x ∈ s, ∑ y ∈ s, c x * c y * shiftIndicator N 0 x y) := by
    have e : ∀ x y, c x * c y * positiveCovariance d N x y =
        ∑ v ∈ unitLatticeVectors d, ((N : ℝ) + 1) ^ d *
          (c x * c y * shiftIndicator N v x y + c x * c y * shiftIndicator N 0 x y) := by
      intro x y
      unfold positiveCovariance
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    have e1 : ∀ x, ∑ y ∈ s, c x * c y * positiveCovariance d N x y =
        ∑ v ∈ unitLatticeVectors d, ∑ y ∈ s, ((N : ℝ) + 1) ^ d *
          (c x * c y * shiftIndicator N v x y + c x * c y * shiftIndicator N 0 x y) := by
      intro x
      rw [Finset.sum_congr rfl fun y _ => e x y, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [h]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => ?_)
  rw [diagonal_form_eq]
  linarith [shift_form_ge N v s c]

def positiveCorrelator (d N : ℕ) (x : Fin 2 → Fin d → ℤ) : ℂ :=
  (positiveCovariance d N (x 0) (x 1) : ℂ)

theorem ofReal_shiftIndicator (N : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (x : Fin 2 → Fin d → ℤ) :
    (shiftIndicator N v (x 0) (x 1) : ℂ) = axisWeight N v x := by
  unfold shiftIndicator axisWeight
  split_ifs <;> simp

theorem positiveCorrelator_eq (N : ℕ) (x : Fin 2 → Fin d → ℤ) :
    positiveCorrelator d N x = axisPairWeight d N x +
      ((N : ℂ) + 1) ^ d * ((unitLatticeVectors d).card * axisWeight N 0 x) := by
  unfold positiveCorrelator positiveCovariance axisPairWeight
  push_cast
  simp only [ofReal_shiftIndicator]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]

theorem axisWeight_zero_translation (N : ℕ) (b : Fin d → ℤ) (x : Fin 2 → Fin d → ℤ) :
    axisWeight N 0 (fun k => x k + b) = axisWeight N 0 x := by
  unfold axisWeight
  refine if_congr ?_ rfl rfl
  rw [latticeVector_add, latticeVector_add, add_right_comm, add_left_inj]

theorem axisWeight_zero_rotation (N : ℕ) (R : OrthogonalMatrix d) (x y : Fin 2 → Fin d → ℤ)
    (hxy : ∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) :
    axisWeight N 0 y = axisWeight N 0 x := by
  unfold axisWeight
  refine if_congr ?_ rfl rfl
  rw [hxy, hxy, smul_zero, add_zero, add_zero]
  exact (rotatePoint_injective_apply R).eq_iff

theorem positiveCorrelator_translation (N : ℕ) (b : Fin d → ℤ) (x : Fin 2 → Fin d → ℤ) :
    positiveCorrelator d N (fun k => x k + b) = positiveCorrelator d N x := by
  rw [positiveCorrelator_eq, positiveCorrelator_eq, axisPairWeight_translation,
    axisWeight_zero_translation]

theorem positiveCorrelator_hypercubic (N : ℕ) (R : OrthogonalMatrix d)
    (hR : R ∈ hypercubicGroup d) (x y : Fin 2 → Fin d → ℤ)
    (hxy : ∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) :
    positiveCorrelator d N y = positiveCorrelator d N x := by
  rw [positiveCorrelator_eq, positiveCorrelator_eq, axisPairWeight_hypercubic N R hR x y hxy,
    axisWeight_zero_rotation N R x y hxy]

def positiveLatticeFunctional (d N : ℕ) : NPointTest 2 d →ₗ[ℂ] ℂ :=
  axisLatticeFunctional d N +
    ((unitLatticeVectors d).card : ℂ) • (latticeRiemann d N).comp (pairPull 0).toLinearMap

theorem positiveLatticeFunctional_apply (N : ℕ) (f : NPointTest 2 d) :
    positiveLatticeFunctional d N f = axisLatticeFunctional d N f +
      ((unitLatticeVectors d).card : ℂ) * latticeRiemann d N (pairPull 0 f) := rfl

theorem positiveLatticeFunctional_eq_smear (N : ℕ) (f : NPointTest 2 d) :
    positiveLatticeFunctional d N f =
      latticeSmear 2 d (inverseSpacing N) (positiveCorrelator d N) f := by
  have hN : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hc : (inverseSpacing N : ℂ) * ((N : ℂ) + 1) = 1 := by
    unfold inverseSpacing
    push_cast
    field_simp
  have hp : (inverseSpacing N : ℂ) ^ (2 * d) * ((N : ℂ) + 1) ^ d = (inverseSpacing N : ℂ) ^ d := by
    rw [two_mul, pow_add, mul_assoc, ← mul_pow, hc, one_pow, mul_one]
  have h1 := hasSum_sum fun v (hv : v ∈ unitLatticeVectors d) =>
    hasSum_axisWeight N ((mem_unitLatticeVectors v).1 hv).1 f
  have h2 := (hasSum_axisWeight N (v := (0 : EuclideanSpace ℝ (Fin d)))
    (fun _ => ⟨0, by simp⟩) f).mul_left ((unitLatticeVectors d).card : ℂ)
  have h := h1.add h2
  rw [positiveLatticeFunctional_apply, axisLatticeFunctional_apply, ← h.tsum_eq, latticeSmear,
    ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [positiveCorrelator_eq, axisPairWeight, ← Finset.mul_sum, ← Finset.sum_mul, ← hp]
  ring

def positiveSeminorm (d : ℕ) : Seminorm ℂ (NPointTest 2 d) :=
  axisSeminorm d + ((unitLatticeVectors d).card * Real.toNNReal (riemannConstant d)) •
    (riemannSeminorm d).comp (pairPull 0).toLinearMap

theorem positiveSeminorm_apply (f : NPointTest 2 d) : positiveSeminorm d f =
    axisSeminorm d f +
      (unitLatticeVectors d).card * (riemannConstant d * riemannSeminorm d (pairPull 0 f)) := by
  have h : (Real.toNNReal (riemannConstant d) : ℝ) = riemannConstant d :=
    Real.coe_toNNReal _ (riemannConstant_nonneg d)
  have h1 : positiveSeminorm d f = axisSeminorm d f +
      ((unitLatticeVectors d).card * (Real.toNNReal (riemannConstant d) : ℝ)) *
        riemannSeminorm d (pairPull 0 f) := rfl
  rw [h1, h, mul_assoc]

theorem positiveSeminorm_continuous (d : ℕ) : Continuous (positiveSeminorm d) := by
  have h : (⇑(positiveSeminorm d) : NPointTest 2 d → ℝ) = _ := funext positiveSeminorm_apply
  rw [h]
  exact (axisSeminorm_continuous d).add (continuous_const.mul
    (continuous_const.mul ((riemannSeminorm_continuous d).comp (pairPull 0).continuous)))

theorem positiveLatticeFunctional_bound (N : ℕ) (f : NPointTest 2 d) :
    ‖positiveLatticeFunctional d N f‖ ≤ positiveSeminorm d f := by
  rw [positiveLatticeFunctional_apply, positiveSeminorm_apply]
  refine (norm_add_le _ _).trans (add_le_add (axisLatticeFunctional_bound N f) ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (schwartz_lattice_sum_uniform_bound (inverseSpacing_pos N) (inverseSpacing_le_one N) _)
    (Nat.cast_nonneg _)

def positiveLimit (d : ℕ) (f : NPointTest 2 d) : ℂ :=
  axisPairFunctional d f + ((unitLatticeVectors d).card : ℂ) * pairFunctional 0 f

theorem positiveLatticeFunctional_tendsto (f : NPointTest 2 d) :
    Tendsto (fun N => positiveLatticeFunctional d N f) atTop (𝓝 (positiveLimit d f)) := by
  simp only [positiveLatticeFunctional_apply]
  exact (axisLatticeFunctional_tendsto f).add (tendsto_const_nhds.mul
    (schwartz_lattice_sum_tendsto_integral tendsto_inverseSpacing
      (Eventually.of_forall inverseSpacing_pos) (pairPull 0 f)))

theorem positiveLimit_translation_invariant : IsTranslationInvariant (positiveLimit d) := by
  intro b f
  unfold positiveLimit
  rw [axisPairFunctional_translation_invariant b f, pairFunctional_translate]

theorem positiveLimit_hypercubic_invariant : IsHypercubicInvariant (positiveLimit d) := by
  intro R hR f
  unfold positiveLimit
  rw [axisPairFunctional_hypercubic_invariant R hR f, pairFunctional_rotate, map_zero]

theorem positiveLimit_not_euclidean {i j : Fin d} (hij : i ≠ j) :
    ¬ IsEuclideanInvariant (positiveLimit d) := by
  intro h
  refine axisPairFunctional_not_euclidean hij fun R b f => ?_
  have h1 := h R b f
  unfold positiveLimit at h1
  rw [pairFunctional_translate, pairFunctional_rotate, map_zero] at h1
  exact add_right_cancel h1

theorem positive_lattice_covariance_limit_not_euclidean {i j : Fin d} (hij : i ≠ j) :
    ∃ (a : ℕ → ℝ) (K : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
      (G : ℕ → (Fin 2 → Fin d → ℤ) → ℂ) (T : ℕ → NPointTest 2 d →ₗ[ℂ] ℂ)
      (p : Seminorm ℂ (NPointTest 2 d)) (S : NPointTest 2 d → ℂ),
      Tendsto a atTop (𝓝 0) ∧ (∀ N, 0 < a N) ∧
      (∀ N x y, K N x y = K N y x) ∧
      (∀ N (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ),
        0 ≤ ∑ x ∈ s, ∑ y ∈ s, c x * c y * K N x y) ∧
      (∀ N x, G N x = (K N (x 0) (x 1) : ℂ)) ∧
      (∀ N f, T N f = latticeSmear 2 d (a N) (G N) f) ∧
      (∀ N (b : Fin d → ℤ) x, G N (fun k => x k + b) = G N x) ∧
      (∀ N, ∀ R ∈ hypercubicGroup d, ∀ x y : Fin 2 → Fin d → ℤ,
        (∀ k, latticeVector 1 (y k) = rotatePoint R (latticeVector 1 (x k))) → G N y = G N x) ∧
      Continuous p ∧ (∀ N f, ‖T N f‖ ≤ p f) ∧
      (∀ f, Tendsto (fun N => T N f) atTop (𝓝 (S f))) ∧
      IsTranslationInvariant S ∧ IsHypercubicInvariant S ∧ ¬ IsEuclideanInvariant S :=
  ⟨inverseSpacing, positiveCovariance d, positiveCorrelator d, positiveLatticeFunctional d,
    positiveSeminorm d, positiveLimit d, tendsto_inverseSpacing, inverseSpacing_pos,
    positiveCovariance_symm, positiveCovariance_posSemidef, fun _ _ => rfl,
    positiveLatticeFunctional_eq_smear, positiveCorrelator_translation,
    positiveCorrelator_hypercubic, positiveSeminorm_continuous d,
    positiveLatticeFunctional_bound, positiveLatticeFunctional_tendsto,
    positiveLimit_translation_invariant, positiveLimit_hypercubic_invariant,
    positiveLimit_not_euclidean hij⟩

assert_no_sorry positive_lattice_covariance_limit_not_euclidean
assert_pure_kernel positive_lattice_covariance_limit_not_euclidean

end PhysProof.Constructive.LatticeContinuum
