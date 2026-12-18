import PhysProof.Physics.QFT.FreeField.FreeScalarFiniteTubeCovarianceReduction

/-! Norm cost of finite-tube vacuum approximation — Establishes that for a fixed left operator, convergence of the right operator's forward vacuum image suffices for covariance convergence. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.FreeScalarTubeApproximationCost

open BoseFockSpace FreeScalarVacuumAlgebraNet FreeScalarNormControlledApproximation
open FreeScalarUniformCovarianceTransfer FreeScalarFiniteTubeGeometry
open FreeScalarFiniteTubeCovarianceReduction FreeScalarCompactLocalMode
open FreeScalarSeparatedCovarianceNonzero FreeScalarMassiveJointSupport

variable (m : ℝ) (hm : 0 < m)

theorem covariance_tendsto_of_forward_vacuum_error
    (A D : Op m hm) (Dn : ℕ → Op m hm)
    (herror : Tendsto
      (fun n => ‖(Dn n - D) (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0)) :
    Tendsto (fun n => vacuumCovariance m hm A (Dn n)) atTop
      (𝓝 (vacuumCovariance m hm A D)) := by
  have hzero : Tendsto
      (fun n => vacuumCovariance m hm A (Dn n) - vacuumCovariance m hm A D)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => covariance_error_le m hm A (Dn n) D)
      (by simpa only [mul_zero] using herror.const_mul (2 * ‖A‖))
  simpa only [sub_add_cancel, zero_add] using
    hzero.add_const (vacuumCovariance m hm A D)

theorem no_bounded_estimate_of_weighted_norm_tendsto_zero
    (A : regionAlgebra m hm box) (D : Op m hm)
    (Dn : ∀ n : ℕ, regionAlgebra m hm (tubeSequence n))
    (hne : vacuumCovariance m hm A D ≠ 0)
    (herror : Tendsto
      (fun n => ‖((Dn n : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖)
      atTop (𝓝 0))
    (Δ C : ℝ)
    (hcost : Tendsto
      (fun n => ‖(Dn n : Op m hm)‖ * Real.exp (-Δ * separation n))
      atTop (𝓝 0)) :
    ¬ BoundedCovarianceEstimate m hm Δ C := by
  intro hbounded
  have hlimit := covariance_tendsto_of_forward_vacuum_error m hm A D
    (fun n => (Dn n : Op m hm)) herror
  have hb (n : ℕ) : ‖vacuumCovariance m hm A (Dn n)‖ ≤
      (C * ‖(A : Op m hm)‖) *
        (‖(Dn n : Op m hm)‖ * Real.exp (-Δ * separation n)) := by
    have hn : 8 ≤ (n : ℝ) + 8 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    simpa only [mul_assoc] using hbounded box (tubeSequence n)
      box_bounded (tube_bounded hn) A (Dn n) (tube_locality hn)
      (separation n) (separation_pos n) (sequence_separation n)
  have hzero : Tendsto (fun n => vacuumCovariance m hm A (Dn n)) atTop (𝓝 0) :=
    squeeze_zero_norm hb
      (by simpa only [mul_zero] using hcost.const_mul (C * ‖(A : Op m hm)‖))
  exact hne (tendsto_nhds_unique hlimit hzero)

theorem no_bounded_estimate_of_norm_budget
    (A : regionAlgebra m hm box) (D : Op m hm)
    (Dn : ∀ n : ℕ, regionAlgebra m hm (tubeSequence n))
    (hne : vacuumCovariance m hm A D ≠ 0)
    (herror : Tendsto
      (fun n => ‖((Dn n : Op m hm) - D) (vacuum (OneParticleSpace m hm))‖)
      atTop (𝓝 0))
    (K : ℕ → ℝ) (hK : ∀ n, ‖(Dn n : Op m hm)‖ ≤ K n)
    (Δ C : ℝ)
    (hbudget : Tendsto (fun n => K n * Real.exp (-Δ * separation n))
      atTop (𝓝 0)) :
    ¬ BoundedCovarianceEstimate m hm Δ C := by
  apply no_bounded_estimate_of_weighted_norm_tendsto_zero m hm A D Dn hne herror Δ C
  exact squeeze_zero
    (fun n => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hK n) (Real.exp_nonneg _)) hbudget

theorem half_rate_budget_tendsto_zero (Δ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun n => Real.exp ((Δ / 2) * separation n) *
      Real.exp (-Δ * separation n)) atTop (𝓝 0) := by
  have heq (n : ℕ) : Real.exp ((Δ / 2) * separation n) *
      Real.exp (-Δ * separation n) = Real.exp (-(Δ / 2) * separation n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [heq]
  exact rate_tendsto_zero (half_pos hΔ)

theorem half_rate_budget_tendsto_atTop (Δ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun n => Real.exp ((Δ / 2) * separation n)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (separation_tendsto.const_mul_atTop (half_pos hΔ))

theorem full_rate_budget_cost_eq_one (Δ : ℝ) (n : ℕ) :
    Real.exp (Δ * separation n) * Real.exp (-Δ * separation n) = 1 := by
  rw [← Real.exp_add]
  convert Real.exp_zero using 1
  congr 1
  ring

theorem full_rate_budget_not_tendsto_zero (Δ : ℝ) :
    ¬ Tendsto (fun n => Real.exp (Δ * separation n) *
      Real.exp (-Δ * separation n)) atTop (𝓝 0) := by
  intro h
  simp_rw [full_rate_budget_cost_eq_one] at h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact one_ne_zero h10

theorem zero_sequence_control (A : Op m hm) (Δ : ℝ) :
    Tendsto (fun n : ℕ =>
      ‖(((0 : regionAlgebra m hm (tubeSequence n)) : Op m hm) - 0)
        (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖((0 : regionAlgebra m hm (tubeSequence n)) : Op m hm)‖ *
      Real.exp (-Δ * separation n)) atTop (𝓝 0) ∧
    vacuumCovariance m hm A 0 = 0 := by
  refine ⟨?_, ?_, (FreeScalarUniformCovarianceTransfer.zero_covariance_control m hm A).2⟩
  · change Tendsto (fun _ : ℕ =>
      ‖((0 : Op m hm) - 0) (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0)
    simp only [sub_self]
    change Tendsto (fun _ : ℕ => ‖(0 : ScalarFockSpace m hm)‖) atTop (𝓝 0)
    simpa only [norm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · simp

theorem actual_pair_budget_incompatibility_control :
    ∃ A : regionAlgebra m hm box, ∃ D : regionAlgebra m hm separatedBox,
      vacuumCovariance m hm A D ≠ 0 ∧
      ∀ (Dn : ∀ n : ℕ, regionAlgebra m hm (tubeSequence n)) (K : ℕ → ℝ) (Δ C : ℝ),
        Tendsto (fun n => ‖((Dn n : Op m hm) - (D : Op m hm))
          (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0) →
        (∀ n, ‖(Dn n : Op m hm)‖ ≤ K n) →
        Tendsto (fun n => K n * Real.exp (-Δ * separation n)) atTop (𝓝 0) →
        ¬ BoundedCovarianceEstimate m hm Δ C := by
  obtain ⟨A, D, hne, _⟩ := actual_pair_incompatibility_control m hm
  exact ⟨A, D, hne, fun Dn K Δ C herror hK hbudget =>
    no_bounded_estimate_of_norm_budget m hm A D Dn hne herror K hK Δ C hbudget⟩

example (A : Op m hm) :
    Tendsto (fun _ : ℕ => vacuumCovariance m hm A (1 : Op m hm)) atTop
      (𝓝 (vacuumCovariance m hm A (1 : Op m hm))) := by
  apply covariance_tendsto_of_forward_vacuum_error m hm A 1 (fun _ => 1)
  simp only [sub_self]
  change Tendsto (fun _ : ℕ => ‖(0 : ScalarFockSpace m hm)‖) atTop (𝓝 0)
  simpa only [norm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

example : Tendsto (fun n => Real.exp (separation n)) atTop atTop ∧
    Tendsto (fun n => Real.exp (separation n) * Real.exp (-2 * separation n))
      atTop (𝓝 0) := by
  constructor
  · simpa using half_rate_budget_tendsto_atTop 2 (by norm_num)
  · simpa using half_rate_budget_tendsto_zero 2 (by norm_num)

example : ¬ Tendsto (fun n => Real.exp (2 * separation n) *
    Real.exp (-2 * separation n)) atTop (𝓝 0) :=
  full_rate_budget_not_tendsto_zero 2

assert_pure_kernel covariance_tendsto_of_forward_vacuum_error
assert_pure_kernel no_bounded_estimate_of_weighted_norm_tendsto_zero
assert_pure_kernel no_bounded_estimate_of_norm_budget
assert_pure_kernel half_rate_budget_tendsto_zero
assert_pure_kernel half_rate_budget_tendsto_atTop
assert_pure_kernel full_rate_budget_cost_eq_one
assert_pure_kernel full_rate_budget_not_tendsto_zero
assert_pure_kernel zero_sequence_control
assert_pure_kernel actual_pair_budget_incompatibility_control

end PhysProof.FreeScalarTubeApproximationCost
