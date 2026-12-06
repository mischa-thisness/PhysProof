import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Star
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Geometry.FiberBundle.HorizontalLiftPicard
import PhysProof.Analysis.Matrix.DeterminantDerivative
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Matrix Horizontal Lift — The item-2 falsifier, RUN — does Mathlib's existing ODE API solve the matrix-group lift equation g' = -A(t)g at a fraction of the Layer-7 estimate? -/

namespace PhysProof

namespace MatrixHorizontalLift

open Set ODE
open scoped NNReal

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem lipschitzWith_neg_mulLeft (Amat : 𝔸) :
    LipschitzWith ‖Amat‖₊ (fun g : 𝔸 => -(Amat * g)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h : -(Amat * x) - -(Amat * y) = Amat * (y - x) := by noncomm_ring
  rw [h]
  calc ‖Amat * (y - x)‖ ≤ ‖Amat‖ * ‖y - x‖ := norm_mul_le _ _
    _ = ‖Amat‖ * ‖x - y‖ := by rw [norm_sub_rev]
    _ = ↑‖Amat‖₊ * ‖x - y‖ := by rw [coe_nnnorm]

theorem isPicardLindelof_neg_mulLeft
    (A : ℝ → 𝔸) (T : ℝ) (hT0 : 0 ≤ T) (g₀ : 𝔸)
    (C a L : ℝ≥0)
    (hA : ∀ g ∈ Metric.closedBall g₀ (a : ℝ), ContinuousOn (fun t => -(A t * g)) (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ∀ g ∈ Metric.closedBall g₀ (a : ℝ), ‖-(A t * g)‖ ≤ L)
    (hstep : (L : ℝ) * T ≤ a) :
    IsPicardLindelof (fun t g => -(A t * g))
      (tmin := 0) (tmax := T) ⟨0, le_refl 0, hT0⟩ g₀ a 0 L C where
  lipschitzOnWith t ht :=
    ((lipschitzWith_neg_mulLeft (A t)).lipschitzOnWith).weaken (hC t ht)
  continuousOn g hg := hA g hg
  norm_le t ht g hg := hL t ht g hg
  mul_max_le := by
    simpa [max_eq_left hT0] using hstep

theorem matrixLift_exists
    (A : ℝ → 𝔸) (T : ℝ) (hT0 : 0 ≤ T) (g₀ : 𝔸)
    (C a L : ℝ≥0)
    (hA : ∀ g ∈ Metric.closedBall g₀ (a : ℝ), ContinuousOn (fun t => -(A t * g)) (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hL : ∀ t ∈ Icc (0 : ℝ) T, ∀ g ∈ Metric.closedBall g₀ (a : ℝ), ‖-(A t * g)‖ ≤ L)
    (hstep : (L : ℝ) * T ≤ a) :
    ∃ g : ℝ → 𝔸, g 0 = g₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t := by
  obtain ⟨α, hα0, hα⟩ := (isPicardLindelof_neg_mulLeft A T hT0 g₀ C a L
    hA hC hL hstep).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

theorem matrixLift_unique
    (A : ℝ → 𝔸) (T : ℝ) (g₁ g₂ : ℝ → 𝔸)
    (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hg₁ : ContinuousOn g₁ (Icc 0 T))
    (hg₁' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g₁ (-(A t * g₁ t)) (Ici t) t)
    (hg₂ : ContinuousOn g₂ (Icc 0 T))
    (hg₂' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g₂ (-(A t * g₂ t)) (Ici t) t)
    (h0 : g₁ 0 = g₂ 0) :
    EqOn g₁ g₂ (Icc 0 T) := by
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun t g => -(A t * g)) (s := fun _ => univ) (K := C)
    (fun t ht => ?_) hg₁ hg₁' (fun t _ => mem_univ _)
    hg₂ hg₂' (fun t _ => mem_univ _) h0
  exact ((lipschitzWith_neg_mulLeft (A t)).lipschitzOnWith).weaken (hC t ht)

section Unitary

variable [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

theorem lipschitzWith_conjugationField (Amat : 𝔸) :
    LipschitzWith (2 * ‖Amat‖₊) (fun X : 𝔸 => -(Amat * X) + X * Amat) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h : (-(Amat * x) + x * Amat) - (-(Amat * y) + y * Amat)
      = -(Amat * (x - y)) + (x - y) * Amat := by noncomm_ring
  rw [h]
  calc ‖-(Amat * (x - y)) + (x - y) * Amat‖
      ≤ ‖-(Amat * (x - y))‖ + ‖(x - y) * Amat‖ := norm_add_le _ _
    _ = ‖Amat * (x - y)‖ + ‖(x - y) * Amat‖ := by rw [norm_neg]
    _ ≤ ‖Amat‖ * ‖x - y‖ + ‖x - y‖ * ‖Amat‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (2 * ‖Amat‖) * ‖x - y‖ := by ring
    _ = ↑(2 * ‖Amat‖₊) * ‖x - y‖ := by
        rw [NNReal.coe_mul, coe_nnnorm]
        norm_num

theorem matrixLift_star_mul_conserved
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸)
    (hanti : ∀ t ∈ Ico (0 : ℝ) T, star (A t) = -(A t))
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t)
    (h0 : star (g 0) * g 0 = 1) :
    ∀ t ∈ Icc (0 : ℝ) T, star (g t) * g t = 1 := by
  have key : ∀ t ∈ Icc (0 : ℝ) T,
      star (g t) * g t = star (g 0) * g 0 := by
    refine constant_of_has_deriv_right_zero (hg.star.mul hg) ?_
    intro t ht
    have h := ((hg' t ht).star).mul (hg' t ht)
    have hzero : star (-(A t * g t)) * g t + star (g t) * -(A t * g t)
        = 0 := by
      rw [star_neg, star_mul, hanti t ht]
      noncomm_ring
    show HasDerivWithinAt (fun τ => star (g τ) * g τ) 0 (Ici t) t
    rw [← hzero]
    exact h
  intro t ht
  rw [key t ht, h0]

theorem matrixLift_mul_star_conserved
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸)
    (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Ico (0 : ℝ) T, star (A t) = -(A t))
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t)
    (h0 : g 0 * star (g 0) = 1) :
    ∀ t ∈ Icc (0 : ℝ) T, g t * star (g t) = 1 := by
  have key : EqOn (fun t => g t * star (g t)) (fun _ => (1 : 𝔸))
      (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun t X => -(A t * X) + X * A t) (s := fun _ => univ)
      (K := 2 * C) (fun t ht => ?_) (hg.mul hg.star) (fun t ht => ?_)
      (fun t _ => mem_univ _) continuousOn_const (fun t ht => ?_)
      (fun t _ => mem_univ _) (by simpa using h0)
    ·
      exact (lipschitzWith_conjugationField (A t)).lipschitzOnWith.weaken
        (mul_le_mul_right (hC t ht) 2)
    ·
      have h := (hg' t ht).mul ((hg' t ht).star)
      show HasDerivWithinAt (fun τ => g τ * star (g τ))
        (-(A t * (g t * star (g t))) + (g t * star (g t)) * A t)
        (Ici t) t
      have heq : -(A t * (g t * star (g t))) + (g t * star (g t)) * A t
          = -(A t * g t) * star (g t) + g t * star (-(A t * g t)) := by
        rw [star_neg, star_mul, hanti t ht]
        noncomm_ring
      rw [heq]
      exact h
    ·
      show HasDerivWithinAt (fun _ : ℝ => (1 : 𝔸))
        (-(A t * (1 : 𝔸)) + (1 : 𝔸) * A t) (Ici t) t
      have hval : -(A t * (1 : 𝔸)) + (1 : 𝔸) * A t = 0 := by simp
      rw [hval]
      exact hasDerivWithinAt_const t (Ici t) 1
  intro t ht
  simpa using key ht

theorem matrixLift_mem_unitary
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸)
    (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Ico (0 : ℝ) T, star (A t) = -(A t))
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t)
    (h0 : g 0 ∈ unitary 𝔸) :
    ∀ t ∈ Icc (0 : ℝ) T, g t ∈ unitary 𝔸 := by
  obtain ⟨h0l, h0r⟩ := Unitary.mem_iff.mp h0
  intro t ht
  exact Unitary.mem_iff.mpr
    ⟨matrixLift_star_mul_conserved A T g hanti hg hg' h0l t ht,
     matrixLift_mul_star_conserved A T g C hC hanti hg hg' h0r t ht⟩

example : star Complex.I = -Complex.I := by simp

example : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => (1 : ℂ)) t ∈ unitary ℂ := by
  refine matrixLift_mem_unitary (fun _ => 0) 1 (fun _ => (1 : ℂ)) 0
    ?_ ?_ ?_ ?_ ?_
  · intro t _; simp
  · intro t _; simp
  · exact continuousOn_const
  · intro t _
    simpa using hasDerivWithinAt_const t (Ici t) (1 : ℂ)
  · exact (unitary ℂ).one_mem

end Unitary

section Chaining

theorem matrixLift_chained_exists
    (A : ℝ → 𝔸) (T : ℝ) (hT0 : 0 ≤ T) (g₀ : 𝔸) (C : ℝ≥0)
    (hAc : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C) :
    ∃ g : ℝ → 𝔸, g 0 = g₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t := by
  have hA' : ∀ t ∈ Icc (0 : ℝ) T,
      ‖ContinuousLinearMap.mul ℝ 𝔸 (A t)‖ ≤ (C : ℝ) := by
    intro t ht
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ 𝔸 (A t)).trans
      (by exact_mod_cast hC t ht)
  have hcont : ∀ x : 𝔸,
      ContinuousOn (fun t => -(ContinuousLinearMap.mul ℝ 𝔸 (A t) x)) (Icc 0 T) := by
    intro x
    simp only [ContinuousLinearMap.mul_apply']
    exact (hAc.mul continuousOn_const).neg
  obtain ⟨g, hg0, hg⟩ := exists_horizontalLift_Icc_of_linear (E := 𝔸)
    (A := fun t => ContinuousLinearMap.mul ℝ 𝔸 (A t)) hT0 C hA' hcont g₀
  refine ⟨g, hg0, fun t ht => ?_⟩
  simpa [ContinuousLinearMap.mul_apply'] using hg t ht

example : ∃ g : ℝ → ℂ, g 0 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 100,
    HasDerivWithinAt g (-((fun _ : ℝ => (0 : ℂ)) t * g t)) (Icc (0 : ℝ) 100) t :=
  matrixLift_chained_exists (fun _ => 0) 100 (by norm_num) 1 0
    continuousOn_const (fun t _ => by simp)

example (A : ℝ → ℂ) (T : ℝ) (hT0 : 0 ≤ T) (g₀ : ℂ) (C : ℝ≥0)
    (hAc : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (g' : ℝ → ℂ) (hg'0 : g' 0 = g₀)
    (hg' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g' (-(A t * g' t)) (Icc (0 : ℝ) T) t) :
    ∃ g : ℝ → ℂ, g 0 = g₀ ∧ EqOn g' g (Icc 0 T) := by
  obtain ⟨g, hg0, hg⟩ := matrixLift_chained_exists A T hT0 g₀ C hAc hC
  refine ⟨g, hg0, ?_⟩
  have hA' : ∀ t ∈ Ico (0 : ℝ) T, ‖ContinuousLinearMap.mul ℝ ℂ (A t)‖ ≤ (C : ℝ) :=
    fun t ht => (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (A t)).trans
      (by exact_mod_cast hC t (Ico_subset_Icc_self ht))
  refine horizontalLift_Icc_unique_of_linear
    (A := fun t => ContinuousLinearMap.mul ℝ ℂ (A t)) C hA'
    (fun t ht => ?_) (fun t ht => ?_) (by rw [hg'0, hg0])
  · simpa [ContinuousLinearMap.mul_apply'] using hg' t ht
  · simpa [ContinuousLinearMap.mul_apply'] using hg t ht

end Chaining

section Equivariance

theorem matrixLift_mul_const
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸) (a : 𝔸)
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t) :
    ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (fun τ => g τ * a) (-(A t * (g t * a))) (Ici t) t := by
  intro t ht
  have h := (hg' t ht).mul_const a
  have heq : -(A t * g t) * a = -(A t * (g t * a)) := by noncomm_ring
  rwa [heq] at h

theorem matrixLift_eq_fundamental_mul
    (A : ℝ → 𝔸) (T : ℝ) (Φ g : ℝ → 𝔸) (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hΦ : ContinuousOn Φ (Icc 0 T))
    (hΦ' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt Φ (-(A t * Φ t)) (Ici t) t)
    (hΦ0 : Φ 0 = 1)
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t) :
    EqOn g (fun t => Φ t * g 0) (Icc 0 T) := by
  refine matrixLift_unique A T g (fun t => Φ t * g 0) C hC hg hg'
    (hΦ.mul continuousOn_const) ?_ ?_
  · exact matrixLift_mul_const A T Φ (g 0) hΦ'
  · show g 0 = Φ 0 * g 0
    rw [hΦ0, one_mul]

theorem mul_left_bijective_of_mem_unitary [StarRing 𝔸] (u : 𝔸) (hu : u ∈ unitary 𝔸) :
    Function.Bijective (fun a : 𝔸 => u * a) := by
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp hu
  refine Function.bijective_iff_has_inverse.mpr ⟨fun b => star u * b, ?_, ?_⟩
  · intro a
    show star u * (u * a) = a
    rw [← mul_assoc, hl, one_mul]
  · intro b
    show u * (star u * b) = b
    rw [← mul_assoc, hr, one_mul]

theorem transport_comp (u v : 𝔸) :
    ((fun a : 𝔸 => v * a) ∘ (fun a : 𝔸 => u * a)) = fun a : 𝔸 => (v * u) * a := by
  funext a
  simp [Function.comp, mul_assoc]

example (a : ℂ) (ha : a ≠ 1) :
    (fun _ : ℝ => (1 : ℂ)) ≠ (fun τ : ℝ => (1 : ℂ) * a) := by
  intro h
  exact ha (by simpa using (congrFun h 0).symm)

end Equivariance

section SpecialUnitary

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem matrixLift_det_conserved
    (A : ℝ → Matrix m m ℂ) (T : ℝ) (g : ℝ → Matrix m m ℂ)
    (htrace : ∀ t ∈ Ico (0 : ℝ) T, Matrix.trace (A t) = 0)
    (hcont : ContinuousOn (fun t => (g t).det) (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T, ∀ i j,
      HasDerivWithinAt (fun τ => g τ i j) ((-(A t * g t)) i j) (Ici t) t) :
    ∀ t ∈ Icc (0 : ℝ) T, (g t).det = (g 0).det := by
  refine constant_of_has_deriv_right_zero hcont ?_
  intro t ht
  have hentry : ∀ i j, HasDerivWithinAt (fun τ => g τ i j)
      (((-(A t)) * g t) i j) (Ici t) t := by
    intro i j
    rw [neg_mul]
    exact hg' t ht i j
  have h := MatrixDeterminantDerivative.hasDerivWithinAt_det_of_mulLeft
    (𝕜 := ℝ) g (-(A t)) (Ici t) t hentry
  rwa [Matrix.trace_neg, htrace t ht, neg_zero, zero_mul] at h

theorem matrixLift_det_one
    (A : ℝ → Matrix m m ℂ) (T : ℝ) (g : ℝ → Matrix m m ℂ)
    (htrace : ∀ t ∈ Ico (0 : ℝ) T, Matrix.trace (A t) = 0)
    (hcont : ContinuousOn (fun t => (g t).det) (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T, ∀ i j,
      HasDerivWithinAt (fun τ => g τ i j) ((-(A t * g t)) i j) (Ici t) t)
    (h0 : (g 0).det = 1) :
    ∀ t ∈ Icc (0 : ℝ) T, (g t).det = 1 := by
  intro t ht
  rw [matrixLift_det_conserved A T g htrace hcont hg' t ht, h0]

theorem matrixLift_mem_specialUnitaryGroup
    (A : ℝ → Matrix m m ℂ) (T : ℝ) (g : ℝ → Matrix m m ℂ)
    (htrace : ∀ t ∈ Ico (0 : ℝ) T, Matrix.trace (A t) = 0)
    (hcont : ContinuousOn (fun t => (g t).det) (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T, ∀ i j,
      HasDerivWithinAt (fun τ => g τ i j) ((-(A t * g t)) i j) (Ici t) t)
    (hunitary : ∀ t ∈ Icc (0 : ℝ) T, g t ∈ Matrix.unitaryGroup m ℂ)
    (h0 : (g 0).det = 1) :
    ∀ t ∈ Icc (0 : ℝ) T, g t ∈ Matrix.specialUnitaryGroup m ℂ := fun t ht =>
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨hunitary t ht, matrixLift_det_one A T g htrace hcont hg' h0 t ht⟩

example : ∀ t ∈ Icc (0 : ℝ) 1,
    ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) t).det = 1 := by
  refine matrixLift_det_one (fun _ => 0) 1 (fun _ => 1) ?_ ?_ ?_ ?_
  · intro t _; simp
  · exact continuousOn_const
  · intro t _ i j
    simpa using hasDerivWithinAt_const t (Ici t) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  · simp

example :
    (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
    star (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
      = -(!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Matrix.trace (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp at this
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_apply, Matrix.conjTranspose_apply, Complex.ext_iff]
  · simp [Matrix.trace_fin_two_of]

end SpecialUnitary

section SUBridge

open scoped Matrix.Norms.Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

local instance instFiniteDimensionalRealMatrix :
    FiniteDimensional ℝ (Matrix m m ℂ) :=
  inferInstanceAs (Module.Finite ℝ (m → m → ℂ))

local instance : @ContinuousStar (Matrix m m ℂ)
    ((Matrix.linftyOpNormedRing (n := m) (α := ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace
    ).toTopologicalSpace _ := by
  constructor
  exact continuous_id.matrix_conjTranspose

theorem linftyOp_nnnorm_entry_le (M : Matrix m m ℂ) (i j : m) :
    ‖M i j‖₊ ≤ ‖M‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)

noncomputable def entryL (i j : m) : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous (Matrix.entryLinearMap ℝ ℂ i j) 1 (fun M => by
    rw [one_mul]
    convert NNReal.coe_le_coe.mpr (linftyOp_nnnorm_entry_le M i j) using 1 <;> rfl)

@[simp] theorem entryL_apply (i j : m) (M : Matrix m m ℂ) : entryL i j M = M i j := rfl

theorem hasDerivWithinAt_entry {g : ℝ → Matrix m m ℂ} {G : Matrix m m ℂ}
    {s : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g G s t) (i j : m) :
    HasDerivWithinAt (fun τ => g τ i j) (G i j) s t :=
  (entryL i j).hasFDerivAt.comp_hasDerivWithinAt t hg

theorem matrixLift_mem_specialUnitaryGroup_of_hasDerivWithinAt
    (A : ℝ → Matrix m m ℂ) (T : ℝ) (g : ℝ → Matrix m m ℂ) (C : ℝ≥0)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Ico (0 : ℝ) T, star (A t) = -(A t))
    (htrace : ∀ t ∈ Ico (0 : ℝ) T, Matrix.trace (A t) = 0)
    (hg : ContinuousOn g (Icc 0 T))
    (hg' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t)
    (h0 : g 0 ∈ Matrix.specialUnitaryGroup m ℂ) :
    ∀ t ∈ Icc (0 : ℝ) T, g t ∈ Matrix.specialUnitaryGroup m ℂ := by
  obtain ⟨hu0, hd0⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h0
  refine matrixLift_mem_specialUnitaryGroup A T g htrace ?_ ?_ ?_ hd0
  ·
    exact MatrixDeterminantDerivative.continuousOn_det g (Icc 0 T)
      (fun i j => (entryL i j).continuous.comp_continuousOn hg)
  ·
    exact fun t ht i j => hasDerivWithinAt_entry (hg' t ht) i j
  ·
    exact matrixLift_mem_unitary A T g C hC hanti hg hg' hu0

theorem transport_mem_specialUnitaryGroup {Φt a : Matrix m m ℂ}
    (hΦ : Φt ∈ Matrix.specialUnitaryGroup m ℂ)
    (ha : a ∈ Matrix.specialUnitaryGroup m ℂ) :
    Φt * a ∈ Matrix.specialUnitaryGroup m ℂ :=
  Submonoid.mul_mem _ hΦ ha

theorem exists_matrixLift_mem_specialUnitaryGroup
    (A : ℝ → Matrix m m ℂ) (T : ℝ) (hT0 : 0 ≤ T) (g₀ : Matrix m m ℂ) (C : ℝ≥0)
    (hAc : ContinuousOn A (Icc 0 T))
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖₊ ≤ C)
    (hanti : ∀ t ∈ Icc (0 : ℝ) T, star (A t) = -(A t))
    (htrace : ∀ t ∈ Icc (0 : ℝ) T, Matrix.trace (A t) = 0)
    (h0 : g₀ ∈ Matrix.specialUnitaryGroup m ℂ) :
    ∃ g : ℝ → Matrix m m ℂ, g 0 = g₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, g t ∈ Matrix.specialUnitaryGroup m ℂ := by
  obtain ⟨hu0, hd0⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h0
  obtain ⟨g, hg0, hgd⟩ := matrixLift_chained_exists A T hT0 g₀ C hAc hC
  refine ⟨g, hg0, hgd, ?_⟩
  have hcont : ContinuousOn g (Icc 0 T) := HasDerivWithinAt.continuousOn hgd
  have hIci : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Ici t) t := fun t ht =>
    (hgd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  intro t ht
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · exact matrixLift_mem_unitary A T g C
      (fun s hs => hC s (Ico_subset_Icc_self hs))
      (fun s hs => hanti s (Ico_subset_Icc_self hs))
      hcont hIci (hg0 ▸ hu0) t ht
  · refine matrixLift_det_one A T g
      (fun s hs => htrace s (Ico_subset_Icc_self hs))
      (MatrixDeterminantDerivative.continuousOn_det g (Icc 0 T)
        (fun i j => (entryL i j).continuous.comp_continuousOn hcont))
      (fun s hs i j => hasDerivWithinAt_entry (hIci s hs) i j)
      (hg0 ▸ hd0) t ht

example : ∀ t ∈ Icc (0 : ℝ) 1,
    ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) t)
      ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine matrixLift_mem_specialUnitaryGroup_of_hasDerivWithinAt
    (fun _ => 0) 1 (fun _ => 1) 0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro t _; simp
  · intro t _; simp
  · intro t _; simp
  · exact continuousOn_const
  · intro t _
    convert hasDerivWithinAt_const t (Ici t) (1 : Matrix (Fin 2) (Fin 2) ℂ) using 1 <;>
      first | rfl | simp
  · exact Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(unitary _).one_mem, by simp⟩

end SUBridge

section Reversal

omit [CompleteSpace 𝔸] in
theorem matrixLift_reverse
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun σ => g (T - σ))
        (-((-(A (T - s))) * g (T - s))) (Icc (0 : ℝ) T) s := by
  intro s hs
  obtain ⟨hs0, hsT⟩ := hs
  have hmem : T - s ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  have hmaps : MapsTo (fun σ : ℝ => T - σ) (Icc (0 : ℝ) T) (Icc (0 : ℝ) T) := by
    rintro σ ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  have haff : HasDerivWithinAt (fun σ : ℝ => T - σ) (-1) (Icc (0 : ℝ) T) s := by
    simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) T)).const_sub T
  have h := (hg (T - s) hmem).scomp s haff hmaps
  convert h using 1 <;> simp [Function.comp_def, neg_mul]

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem reverse_involutive (T : ℝ) (g : ℝ → 𝔸) :
    (fun σ : ℝ => (fun τ : ℝ => g (T - τ)) (T - σ)) = g := by
  funext σ
  simp

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem reverse_star_eq_neg [StarAddMonoid 𝔸]
    (A : ℝ → 𝔸) (T : ℝ)
    (hA : ∀ t ∈ Icc (0 : ℝ) T, star (A t) = -A t) :
    ∀ s ∈ Icc (0 : ℝ) T, star (-(A (T - s))) = -(-(A (T - s))) := by
  intro s hs
  obtain ⟨hs0, hsT⟩ := hs
  have hmem : T - s ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith⟩
  rw [star_neg, hA (T - s) hmem]

omit [CompleteSpace 𝔸] in
theorem matrixLift_reverse_star_transport [StarRing 𝔸]
    (A : ℝ → 𝔸) (T : ℝ) (g : ℝ → 𝔸)
    (hg : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t)
    (hg0 : g 0 = 1) (hu : g T ∈ unitary 𝔸) :
    ∃ h : ℝ → 𝔸, h 0 = 1 ∧ h T = star (g T) ∧
      ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt h (-((-(A (T - s))) * h s)) (Icc (0 : ℝ) T) s := by
  refine ⟨fun σ => g (T - σ) * star (g T), ?_, ?_, ?_⟩
  · show g (T - 0) * star (g T) = 1
    rw [sub_zero]
    exact (Unitary.mem_iff.mp hu).2
  · show g (T - T) * star (g T) = star (g T)
    rw [sub_self, hg0, one_mul]
  · intro s hs
    have h := (matrixLift_reverse A T g hg s hs).mul_const (star (g T))
    have heq : -((-(A (T - s))) * g (T - s)) * star (g T)
        = -((-(A (T - s))) * (g (T - s) * star (g T))) := by
      noncomm_ring
    rwa [heq] at h

example (N : 𝔸) (hN : N * N = 0) (T : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun σ : ℝ => (1 : 𝔸) - (T - σ) • N)
        (-((-N) * ((1 : 𝔸) - (T - s) • N))) (Icc (0 : ℝ) T) s := by
  refine matrixLift_reverse (fun _ => N) T (fun t => (1 : 𝔸) - t • N) ?_
  intro t _
  have h : HasDerivWithinAt (fun t : ℝ => (1 : 𝔸) - t • N) (-N) (Icc (0 : ℝ) T) t := by
    convert (hasDerivWithinAt_const t (Icc (0 : ℝ) T) (1 : 𝔸)).sub
      ((hasDerivWithinAt_id t (Icc (0 : ℝ) T)).smul_const N) using 1 <;> first | rfl | simp
  have heq : -(N * ((1 : 𝔸) - t • N)) = -N := by
    rw [mul_sub, mul_one, mul_smul_comm, hN, smul_zero, sub_zero]
  rwa [heq]

example : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (!![0, 1; 0, 0]) = 0 := by
  constructor
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

end Reversal

section Concatenation

noncomputable def concatCoeff (A₁ A₂ : ℝ → 𝔸) (T₁ : ℝ) : ℝ → 𝔸 :=
  fun t => if t < T₁ then A₁ t else A₂ (t - T₁)

noncomputable def concatLift (g₁ g₂ : ℝ → 𝔸) (T₁ : ℝ) : ℝ → 𝔸 :=
  fun t => if t ≤ T₁ then g₁ t else g₂ (t - T₁) * g₁ T₁

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem concatLift_zero (g₁ g₂ : ℝ → 𝔸) (T₁ : ℝ) (hT₁ : 0 ≤ T₁) :
    concatLift g₁ g₂ T₁ 0 = g₁ 0 := by
  simp [concatLift, hT₁]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem concatLift_end (g₁ g₂ : ℝ → 𝔸) (T₁ T₂ : ℝ) (hT₂ : 0 < T₂) :
    concatLift g₁ g₂ T₁ (T₁ + T₂) = g₂ T₂ * g₁ T₁ := by
  have h : ¬ (T₁ + T₂ ≤ T₁) := by linarith
  simp only [concatLift, if_neg h]
  congr 1
  ring_nf

omit [CompleteSpace 𝔸] in
theorem matrixLift_concat
    (A₁ A₂ : ℝ → 𝔸) (T₁ T₂ : ℝ) (g₁ g₂ : ℝ → 𝔸)
    (hg₂0 : g₂ 0 = 1)
    (h₁ : ∀ t ∈ Ico (0 : ℝ) T₁, HasDerivWithinAt g₁ (-(A₁ t * g₁ t)) (Ici t) t)
    (h₂ : ∀ t ∈ Ico (0 : ℝ) T₂, HasDerivWithinAt g₂ (-(A₂ t * g₂ t)) (Ici t) t) :
    ∀ t ∈ Ico (0 : ℝ) (T₁ + T₂),
      HasDerivWithinAt (concatLift g₁ g₂ T₁)
        (-(concatCoeff A₁ A₂ T₁ t * concatLift g₁ g₂ T₁ t)) (Ici t) t := by
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  by_cases hlt : t < T₁
  ·
    have hmem : t ∈ Ico (0 : ℝ) T₁ := ⟨ht0, hlt⟩
    have hval : concatLift g₁ g₂ T₁ t = g₁ t := by
      simp [concatLift, le_of_lt hlt]
    have heq : concatLift g₁ g₂ T₁ =ᶠ[nhdsWithin t (Ici t)] g₁ := by
      refine Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)) ?_
      intro τ hτ
      simp [concatLift, le_of_lt (Set.mem_Iio.mp hτ)]
    have hcoeff : concatCoeff A₁ A₂ T₁ t = A₁ t := by simp [concatCoeff, hlt]
    rw [hval, hcoeff]
    exact (h₁ t hmem).congr_of_eventuallyEq heq hval
  ·
    replace hlt : T₁ ≤ t := not_lt.mp hlt
    have hs0 : 0 ≤ t - T₁ := by linarith
    have hsT : t - T₁ < T₂ := by linarith
    have hmem : t - T₁ ∈ Ico (0 : ℝ) T₂ := ⟨hs0, hsT⟩
    have hEq : Set.EqOn (concatLift g₁ g₂ T₁) (fun τ => g₂ (τ - T₁) * g₁ T₁) (Ici t) := by
      intro τ hτ
      have hτT : T₁ ≤ τ := le_trans hlt hτ
      by_cases hle : τ ≤ T₁
      · have hτeq : τ = T₁ := le_antisymm hle hτT
        simp [concatLift, hτeq, hg₂0]
      · simp [concatLift, hle]
    have hmaps : Set.MapsTo (fun τ : ℝ => τ - T₁) (Ici t) (Ici (t - T₁)) := by
      intro τ hτ
      exact sub_le_sub_right hτ T₁
    have hshift : HasDerivWithinAt (fun τ : ℝ => τ - T₁) 1 (Ici t) t := by
      simpa using (hasDerivWithinAt_id t (Ici t)).sub_const T₁
    have hcomp : HasDerivWithinAt (fun τ => g₂ (τ - T₁))
        (-(A₂ (t - T₁) * g₂ (t - T₁))) (Ici t) t := by
      have := (h₂ (t - T₁) hmem).scomp t hshift hmaps
      convert this using 1 <;> simp [Function.comp_def]
    have hmul := hcomp.mul_const (g₁ T₁)
    have hval : concatLift g₁ g₂ T₁ t = g₂ (t - T₁) * g₁ T₁ := hEq Set.self_mem_Ici
    have hcoeff : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by
      simp [concatCoeff, not_lt.mpr hlt]
    rw [hval, hcoeff]
    have hring : -(A₂ (t - T₁) * g₂ (t - T₁)) * g₁ T₁
        = -(A₂ (t - T₁) * (g₂ (t - T₁) * g₁ T₁)) := by noncomm_ring
    rw [hring] at hmul
    exact hmul.congr (fun s hs => hEq hs) hval

example (N : 𝔸) (hN : N * N = 0) (T₁ T₂ : ℝ) :
    ∀ t ∈ Ico (0 : ℝ) (T₁ + T₂),
      HasDerivWithinAt (concatLift (fun t => (1 : 𝔸) - t • N) (fun _ => (1 : 𝔸)) T₁)
        (-(concatCoeff (fun _ => N) (fun _ => 0) T₁ t *
            concatLift (fun t => (1 : 𝔸) - t • N) (fun _ => (1 : 𝔸)) T₁ t)) (Ici t) t := by
  refine matrixLift_concat (fun _ => N) (fun _ => 0) T₁ T₂ _ _ rfl ?_ ?_
  · intro t _
    have h : HasDerivWithinAt (fun t : ℝ => (1 : 𝔸) - t • N) (-N) (Ici t) t := by
      convert (hasDerivWithinAt_const t (Ici t) (1 : 𝔸)).sub
        ((hasDerivWithinAt_id t (Ici t)).smul_const N) using 1 <;> first | rfl | simp
    have heq : -(N * ((1 : 𝔸) - t • N)) = -N := by
      rw [mul_sub, mul_one, mul_smul_comm, hN, smul_zero, sub_zero]
    rwa [heq]
  · intro t _
    simpa using hasDerivWithinAt_const t (Ici t) (1 : 𝔸)

end Concatenation

section EndpointRest

def RestsAtEnds (A : ℝ → 𝔸) (T ε : ℝ) : Prop :=
  (∀ t, 0 ≤ t → t < ε → A t = 0) ∧ (∀ t, T - ε < t → t ≤ T → A t = 0)

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restsAtEnds_reverse (A : ℝ → 𝔸) (T ε : ℝ) (h : RestsAtEnds A T ε) :
    RestsAtEnds (fun σ => -A (T - σ)) T ε := by
  obtain ⟨hlo, hhi⟩ := h
  constructor
  · intro t ht0 htε
    have : T - ε < T - t := by linarith
    simp [hhi (T - t) this (by linarith)]
  · intro t htε htT
    have h0 : (0 : ℝ) ≤ T - t := by linarith
    simp [hlo (T - t) h0 (by linarith)]

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem concatCoeff_eqOn_left
    (A₁ A₂ : ℝ → 𝔸) (T₁ : ℝ) (hseam : A₁ T₁ = A₂ 0) :
    Set.EqOn (concatCoeff A₁ A₂ T₁) A₁ (Set.Icc 0 T₁) := by
  intro t ht
  by_cases hlt : t < T₁
  · simp [concatCoeff, hlt]
  · have htT : t = T₁ := le_antisymm ht.2 (not_lt.mp hlt)
    simp [concatCoeff, htT, hseam]

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem seam_agree_of_restsAtEnds
    (A₁ A₂ : ℝ → 𝔸) (T₁ T₂ ε : ℝ) (hε : 0 < ε)
    (h₁ : RestsAtEnds A₁ T₁ ε) (h₂ : RestsAtEnds A₂ T₂ ε) :
    A₁ T₁ = A₂ 0 := by
  rw [h₁.2 T₁ (by linarith) le_rfl, h₂.1 0 le_rfl hε]

omit [CompleteSpace 𝔸] in
theorem matrixLift_concat_Icc
    (A₁ A₂ : ℝ → 𝔸) (T₁ T₂ : ℝ) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (g₁ g₂ : ℝ → 𝔸) (hg₂0 : g₂ 0 = 1) (hseam : A₁ T₁ = A₂ 0)
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      HasDerivWithinAt g₁ (-(A₁ t * g₁ t)) (Set.Icc (0 : ℝ) T₁) t)
    (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) T₂,
      HasDerivWithinAt g₂ (-(A₂ t * g₂ t)) (Set.Icc (0 : ℝ) T₂) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) (T₁ + T₂),
      HasDerivWithinAt (concatLift g₁ g₂ T₁)
        (-(concatCoeff A₁ A₂ T₁ t * concatLift g₁ g₂ T₁ t))
        (Set.Icc (0 : ℝ) (T₁ + T₂)) t := by
  have hcoeff := concatCoeff_eqOn_left A₁ A₂ T₁ hseam
  have hL : ∀ t ∈ Set.Icc (0 : ℝ) T₁,
      HasDerivWithinAt g₁ (-(concatCoeff A₁ A₂ T₁ t * g₁ t))
        (Set.Icc (0 : ℝ) T₁) t := by
    intro t ht
    rw [hcoeff ht]
    exact h₁ t ht
  have hR : ∀ t ∈ Set.Icc T₁ (T₁ + T₂),
      HasDerivWithinAt (fun u => g₂ (u - T₁) * g₁ T₁)
        (-(concatCoeff A₁ A₂ T₁ t * (g₂ (t - T₁) * g₁ T₁)))
        (Set.Icc T₁ (T₁ + T₂)) t := by
    intro t ht
    obtain ⟨htlo, hthi⟩ := ht
    have hmem : t - T₁ ∈ Set.Icc (0 : ℝ) T₂ := ⟨by linarith, by linarith⟩
    have hmaps : Set.MapsTo (fun u : ℝ => u - T₁) (Set.Icc T₁ (T₁ + T₂))
        (Set.Icc (0 : ℝ) T₂) := by
      rintro u ⟨u0, u1⟩
      exact ⟨by linarith, by linarith⟩
    have hshift : HasDerivWithinAt (fun u : ℝ => u - T₁) 1
        (Set.Icc T₁ (T₁ + T₂)) t := by
      simpa using (hasDerivWithinAt_id t (Set.Icc T₁ (T₁ + T₂))).sub_const T₁
    have hcomp : HasDerivWithinAt (fun u => g₂ (u - T₁))
        (-(A₂ (t - T₁) * g₂ (t - T₁))) (Set.Icc T₁ (T₁ + T₂)) t := by
      convert (h₂ (t - T₁) hmem).scomp t hshift hmaps using 1 <;>
        simp [Function.comp_def]
    have hmul := hcomp.mul_const (g₁ T₁)
    have hc : concatCoeff A₁ A₂ T₁ t = A₂ (t - T₁) := by
      simp [concatCoeff, not_lt.mpr htlo]
    rw [hc]
    have hring : -(A₂ (t - T₁) * g₂ (t - T₁)) * g₁ T₁
        = -(A₂ (t - T₁) * (g₂ (t - T₁) * g₁ T₁)) := by noncomm_ring
    rwa [hring] at hmul
  have hstate : g₁ T₁ = (fun u => g₂ (u - T₁) * g₁ T₁) T₁ := by
    simp [hg₂0]
  have hglue := PhysProof.hasDerivWithinAt_Icc_glue_gen
    (f := fun t x => -(concatCoeff A₁ A₂ T₁ t * x))
    hT₁ (by linarith : T₁ ≤ T₁ + T₂) hL hR hstate
  intro t ht
  exact hglue t ht

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restsAtEnds_concat (A₁ A₂ : ℝ → 𝔸) (T₁ T₂ ε : ℝ)
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (h₁ : RestsAtEnds A₁ T₁ ε) (h₂ : RestsAtEnds A₂ T₂ ε) :
    RestsAtEnds (concatCoeff A₁ A₂ T₁) (T₁ + T₂) ε := by
  obtain ⟨h₁lo, h₁hi⟩ := h₁
  obtain ⟨h₂lo, h₂hi⟩ := h₂
  constructor
  · intro t ht0 htε
    by_cases hlt : t < T₁
    · simpa [concatCoeff, hlt] using h₁lo t ht0 htε
    ·
      have hge : T₁ ≤ t := not_lt.mp hlt
      simpa [concatCoeff, hlt] using
        h₂lo (t - T₁) (by linarith) (by linarith)
  · intro t htε htT
    by_cases hlt : t < T₁
    ·
      simpa [concatCoeff, hlt] using
        h₁hi t (by linarith) (le_of_lt hlt)
    · have hge : T₁ ≤ t := not_lt.mp hlt
      simpa [concatCoeff, hlt] using
        h₂hi (t - T₁) (by linarith) (by linarith)

def RestingCoeffs (T ε : ℝ) : Set (ℝ → 𝔸) := {A | RestsAtEnds A T ε}

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
@[simp] theorem mem_restingCoeffs {A : ℝ → 𝔸} {T ε : ℝ} :
    A ∈ RestingCoeffs T ε ↔ RestsAtEnds A T ε := Iff.rfl

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem mapsTo_reverse_restingCoeffs (T ε : ℝ) :
    Set.MapsTo (fun (A : ℝ → 𝔸) σ => -A (T - σ))
      (RestingCoeffs T ε) (RestingCoeffs T ε) :=
  fun _ hA => restsAtEnds_reverse _ T ε hA

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem concat_mem_restingCoeffs {A₁ A₂ : ℝ → 𝔸} {T₁ T₂ ε : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (h₁ : A₁ ∈ RestingCoeffs T₁ ε) (h₂ : A₂ ∈ RestingCoeffs T₂ ε) :
    concatCoeff A₁ A₂ T₁ ∈ RestingCoeffs (T₁ + T₂) ε :=
  restsAtEnds_concat A₁ A₂ T₁ T₂ ε hT₁ hT₂ h₁ h₂

section Reparametrisation

theorem matrixLift_reparam_cross (A g : ℝ → 𝔸) (φ dφ : ℝ → ℝ) (S T : ℝ)
    (hmaps : Set.MapsTo φ (Set.Icc 0 S) (Set.Icc 0 T))
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) S, HasDerivWithinAt φ (dφ s) (Set.Icc 0 S) s)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Set.Icc 0 T) t) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      HasDerivWithinAt (g ∘ φ) (-((dφ s • A (φ s)) * (g ∘ φ) s))
        (Set.Icc 0 S) s := by
  intro s hs
  have hchain := (hg (φ s) (hmaps hs)).scomp s (hφ s hs) hmaps
  have hre : dφ s • -(A (φ s) * g (φ s)) = -((dφ s • A (φ s)) * g (φ s)) := by
    rw [smul_neg, smul_mul_assoc]
  rwa [hre] at hchain

theorem matrixLift_reparam (A g : ℝ → 𝔸) (φ dφ : ℝ → ℝ) (T : ℝ)
    (hmaps : Set.MapsTo φ (Set.Icc 0 T) (Set.Icc 0 T))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt φ (dφ t) (Set.Icc 0 T) t)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (g ∘ φ) (-((dφ t • A (φ t)) * (g ∘ φ) t))
        (Set.Icc 0 T) t :=
  matrixLift_reparam_cross A g φ dφ T T hmaps hφ hg

omit [CompleteSpace 𝔸] in
theorem reparam_mem_restingCoeffs (A : ℝ → 𝔸) (φ dφ : ℝ → ℝ) (T ε : ℝ)
    (hdφ : RestsAtEnds dφ T ε) :
    (fun t => dφ t • A (φ t)) ∈ RestingCoeffs T ε := by
  obtain ⟨hlo, hhi⟩ := hdφ
  exact ⟨fun t h0 hε => by simp [hlo t h0 hε],
         fun t hε hT => by simp [hhi t hε hT]⟩

theorem reparam_endpoints (g : ℝ → 𝔸) (φ : ℝ → ℝ) (T : ℝ)
    (h0 : φ 0 = 0) (hT : φ T = T) :
    (g ∘ φ) 0 = g 0 ∧ (g ∘ φ) T = g T := by
  constructor <;> simp [Function.comp, h0, hT]

theorem reparam_into_restingCoeffs (A g : ℝ → 𝔸) (φ dφ : ℝ → ℝ) (T ε : ℝ)
    (h0 : φ 0 = 0) (hT : φ T = T)
    (hmaps : Set.MapsTo φ (Set.Icc 0 T) (Set.Icc 0 T))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt φ (dφ t) (Set.Icc 0 T) t)
    (hdφ : RestsAtEnds dφ T ε)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Set.Icc 0 T) t) :
    (fun t => dφ t • A (φ t)) ∈ RestingCoeffs T ε ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (g ∘ φ) (-((dφ t • A (φ t)) * (g ∘ φ) t))
        (Set.Icc 0 T) t) ∧
    (g ∘ φ) T = g T :=
  ⟨reparam_mem_restingCoeffs A φ dφ T ε hdφ,
   matrixLift_reparam A g φ dφ T hmaps hφ hg,
   (reparam_endpoints g φ T h0 hT).2⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem reparam_floor_witness (ε : ℝ) :
    (fun _ : ℝ => (0 : ℝ)) 0 = 0 ∧
    (fun _ : ℝ => (0 : ℝ)) 0 = (0 : ℝ) ∧
    Set.MapsTo (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 0) (Set.Icc 0 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 0,
      HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) t)
        (Set.Icc 0 0) t) ∧
    RestsAtEnds (fun _ : ℝ => (0 : ℝ)) 0 ε :=
  ⟨rfl, rfl,
   fun _ hx => by simpa using hx,
   fun _ _ => by simpa using (hasDerivWithinAt_const _ _ (0 : ℝ)),
   ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restsAtEnds_covers_of_lt (dφ : ℝ → 𝔸) (T ε : ℝ) (hlt : T < 2 * ε)
    (h : RestsAtEnds dφ T ε) : ∀ t ∈ Set.Icc (0 : ℝ) T, dφ t = 0 := by
  obtain ⟨hlo, hhi⟩ := h
  intro t ht
  by_cases hcase : t < ε
  · exact hlo t ht.1 hcase
  · exact hhi t (by linarith [not_lt.mp hcase]) ht.2

noncomputable def restSchedule (T ε : ℝ) : ℝ → ℝ :=
  fun t => T * Real.smoothTransition ((t - ε) / (T - 2 * ε))

noncomputable def restScheduleDeriv (T ε : ℝ) : ℝ → ℝ :=
  fun t => T * (deriv Real.smoothTransition ((t - ε) / (T - 2 * ε))
                  * (1 / (T - 2 * ε)))

theorem restSchedule_zero {T ε : ℝ} (hε : 0 < ε) (hT : 2 * ε < T) :
    restSchedule T ε 0 = 0 := by
  have hD : 0 < T - 2 * ε := by linarith
  have h : (0 - ε) / (T - 2 * ε) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
  show T * Real.smoothTransition ((0 - ε) / (T - 2 * ε)) = 0
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem restSchedule_end {T ε : ℝ} (hε : 0 < ε) (hT : 2 * ε < T) :
    restSchedule T ε T = T := by
  have hD : 0 < T - 2 * ε := by linarith
  have h : (1 : ℝ) ≤ (T - ε) / (T - 2 * ε) := by
    rw [le_div_iff₀ hD]; linarith
  show T * Real.smoothTransition ((T - ε) / (T - 2 * ε)) = T
  rw [Real.smoothTransition.one_of_one_le h, mul_one]

theorem restSchedule_mapsTo {T ε : ℝ} (hε : 0 < ε) (hT : 2 * ε < T) :
    Set.MapsTo (restSchedule T ε) (Set.Icc 0 T) (Set.Icc 0 T) := by
  have hT0 : (0 : ℝ) < T := by linarith
  intro t _
  refine ⟨?_, ?_⟩
  · exact mul_nonneg hT0.le (Real.smoothTransition.nonneg _)
  · calc restSchedule T ε t ≤ T * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) hT0.le
      _ = T := mul_one T

theorem restSchedule_hasDerivAt {T ε : ℝ} (_hε : 0 < ε) (hT : 2 * ε < T) (t : ℝ) :
    HasDerivAt (restSchedule T ε) (restScheduleDeriv T ε t) t := by
  have hD : T - 2 * ε ≠ 0 := by intro h; linarith [sub_eq_zero.mp h]
  have hinner : HasDerivAt (fun x : ℝ => (x - ε) / (T - 2 * ε))
      (1 / (T - 2 * ε)) t := by
    simpa using ((hasDerivAt_id t).sub_const ε).div_const (T - 2 * ε)
  have houter : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - ε) / (T - 2 * ε)))
      ((t - ε) / (T - 2 * ε)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by norm_num)).differentiableAt.hasDerivAt
  exact (houter.comp t hinner).const_mul T

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restScheduleDeriv_restsAtEnds {T ε : ℝ} (_hε : 0 < ε) (hT : 2 * ε < T) :
    RestsAtEnds (restScheduleDeriv T ε) T ε := by
  have hD : 0 < T - 2 * ε := by linarith
  have key : ∀ u : ℝ, (u < 0 ∨ 1 < u) → deriv Real.smoothTransition u = 0 := by
    rintro u (hu | hu)
    · have : Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[nhds u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [this.deriv_eq, deriv_const]
  constructor
  · intro t _ htε
    have : (t - ε) / (T - 2 * ε) < 0 := div_neg_of_neg_of_pos (by linarith) hD
    simp [restScheduleDeriv, key _ (Or.inl this)]
  · intro t htε _
    have : (1 : ℝ) < (t - ε) / (T - 2 * ε) := by
      rw [lt_div_iff₀ hD]; linarith
    simp [restScheduleDeriv, key _ (Or.inr this)]

theorem exists_restSchedule {T ε : ℝ} (hε : 0 < ε) (hT : 2 * ε < T) :
    ∃ φ dφ : ℝ → ℝ,
      φ 0 = 0 ∧ φ T = T ∧
      Set.MapsTo φ (Set.Icc 0 T) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt φ (dφ t) (Set.Icc 0 T) t) ∧
      RestsAtEnds dφ T ε :=
  ⟨restSchedule T ε, restScheduleDeriv T ε,
   restSchedule_zero hε hT, restSchedule_end hε hT,
   restSchedule_mapsTo hε hT,
   fun t _ => (restSchedule_hasDerivAt hε hT t).hasDerivWithinAt,
   restScheduleDeriv_restsAtEnds hε hT⟩

theorem exists_reparam_into_restingCoeffs (A g : ℝ → 𝔸) {T ε : ℝ}
    (hε : 0 < ε) (hT : 2 * ε < T)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Set.Icc 0 T) t) :
    ∃ φ dφ : ℝ → ℝ,
      (fun t => dφ t • A (φ t)) ∈ RestingCoeffs T ε ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (g ∘ φ) (-((dφ t • A (φ t)) * (g ∘ φ) t))
          (Set.Icc 0 T) t) ∧
      (g ∘ φ) T = g T := by
  obtain ⟨φ, dφ, h0, hTT, hmaps, hφ, hdφ⟩ := exists_restSchedule hε hT
  exact ⟨φ, dφ, reparam_into_restingCoeffs A g φ dφ T ε h0 hTT hmaps hφ hdφ hg⟩

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restSchedule_climbs :
    restSchedule 3 1 0 = 0 ∧ restSchedule 3 1 3 = 3 ∧
    0 < restSchedule 3 1 (3 / 2) ∧ restSchedule 3 1 (3 / 2) < 3 := by
  have hε : (0 : ℝ) < 1 := one_pos
  have hT : 2 * (1 : ℝ) < 3 := by norm_num
  refine ⟨restSchedule_zero hε hT, restSchedule_end hε hT, ?_, ?_⟩
  · show 0 < 3 * Real.smoothTransition ((3 / 2 - 1) / (3 - 2 * 1))
    have : (0 : ℝ) < (3 / 2 - 1) / (3 - 2 * 1) := by norm_num
    exact mul_pos (by norm_num) (Real.smoothTransition.pos_of_pos this)
  · show 3 * Real.smoothTransition ((3 / 2 - 1) / (3 - 2 * 1)) < 3
    have hlt : Real.smoothTransition ((3 / 2 - 1) / (3 - 2 * 1)) < 1 :=
      Real.smoothTransition.lt_one_of_lt_one (by norm_num)
    calc 3 * Real.smoothTransition ((3 / 2 - 1) / (3 - 2 * 1)) < 3 * 1 :=
          mul_lt_mul_of_pos_left hlt (by norm_num)
      _ = 3 := mul_one 3

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem restScheduleDeriv_continuous (T ε : ℝ) :
    Continuous (restScheduleDeriv T ε) := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  have hinner : Continuous fun t : ℝ => (t - ε) / (T - 2 * ε) :=
    (continuous_id.sub continuous_const).div_const _
  exact continuous_const.mul ((hd.comp hinner).mul continuous_const)

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem exists_restScheduleDeriv_nnbound (T ε : ℝ) :
    ∃ D : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖restScheduleDeriv T ε t‖₊ ≤ D := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (restScheduleDeriv_continuous T ε).continuousOn
  refine ⟨Real.toNNReal D, fun t ht => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact le_max_of_le_left (hD t ht)

theorem exists_restSchedule_bounded {T ε : ℝ} (hε : 0 < ε) (hT : 2 * ε < T) :
    ∃ (φ dφ : ℝ → ℝ) (D : ℝ≥0),
      φ 0 = 0 ∧ φ T = T ∧
      Set.MapsTo φ (Set.Icc 0 T) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt φ (dφ t) (Set.Icc 0 T) t) ∧
      RestsAtEnds dφ T ε ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ‖dφ t‖₊ ≤ D) := by
  obtain ⟨D, hD⟩ := exists_restScheduleDeriv_nnbound T ε
  exact ⟨restSchedule T ε, restScheduleDeriv T ε, D,
    restSchedule_zero hε hT, restSchedule_end hε hT,
    restSchedule_mapsTo hε hT,
    fun t _ => (restSchedule_hasDerivAt hε hT t).hasDerivWithinAt,
    restScheduleDeriv_restsAtEnds hε hT, hD⟩

end Reparametrisation

noncomputable def restBump : ℝ → ℂ := fun t => if 1 < t ∧ t < 3 then 1 else 0

theorem restBump_restsAtEnds : RestsAtEnds restBump 4 1 := by
  constructor
  · intro t _ htε
    have : ¬ (1 < t ∧ t < 3) := fun h => absurd h.1 (by linarith)
    simp [restBump, this]
  · intro t htε _
    have : ¬ (1 < t ∧ t < 3) := fun h => absurd h.2 (by linarith)
    simp [restBump, this]

theorem restBump_ne_zero : restBump 2 ≠ 0 := by
  norm_num [restBump]

theorem concat_restBump_mem :
    concatCoeff restBump restBump 4 ∈ RestingCoeffs (4 + 4) 1 :=
  concat_mem_restingCoeffs (by norm_num) (by norm_num)
    restBump_restsAtEnds restBump_restsAtEnds

theorem concat_restBump_ne_zero_left : concatCoeff restBump restBump 4 2 ≠ 0 := by
  norm_num [concatCoeff, restBump]

theorem concat_restBump_ne_zero_right : concatCoeff restBump restBump 4 6 ≠ 0 := by
  norm_num [concatCoeff, restBump]

end EndpointRest

end MatrixHorizontalLift

end PhysProof

namespace PhysProof
assert_no_sorry MatrixHorizontalLift.lipschitzWith_neg_mulLeft
assert_no_sorry MatrixHorizontalLift.isPicardLindelof_neg_mulLeft
assert_no_sorry MatrixHorizontalLift.matrixLift_exists
assert_no_sorry MatrixHorizontalLift.matrixLift_unique
assert_pure_kernel MatrixHorizontalLift.restsAtEnds_concat
assert_pure_kernel MatrixHorizontalLift.mapsTo_reverse_restingCoeffs
assert_pure_kernel MatrixHorizontalLift.concat_mem_restingCoeffs
assert_pure_kernel MatrixHorizontalLift.restBump_restsAtEnds
assert_pure_kernel MatrixHorizontalLift.concat_restBump_mem
assert_pure_kernel MatrixHorizontalLift.concat_restBump_ne_zero_left
assert_pure_kernel MatrixHorizontalLift.concat_restBump_ne_zero_right
assert_pure_kernel MatrixHorizontalLift.matrixLift_reparam
assert_pure_kernel MatrixHorizontalLift.reparam_mem_restingCoeffs
assert_pure_kernel MatrixHorizontalLift.reparam_endpoints
assert_pure_kernel MatrixHorizontalLift.reparam_into_restingCoeffs
assert_pure_kernel MatrixHorizontalLift.reparam_floor_witness
assert_pure_kernel MatrixHorizontalLift.restsAtEnds_covers_of_lt
assert_pure_kernel MatrixHorizontalLift.restSchedule_zero
assert_pure_kernel MatrixHorizontalLift.restSchedule_end
assert_pure_kernel MatrixHorizontalLift.restSchedule_mapsTo
assert_pure_kernel MatrixHorizontalLift.restSchedule_hasDerivAt
assert_pure_kernel MatrixHorizontalLift.restScheduleDeriv_restsAtEnds
assert_pure_kernel MatrixHorizontalLift.exists_restSchedule
assert_pure_kernel MatrixHorizontalLift.exists_reparam_into_restingCoeffs
assert_pure_kernel MatrixHorizontalLift.restSchedule_climbs
assert_no_sorry MatrixHorizontalLift.lipschitzWith_conjugationField
assert_no_sorry MatrixHorizontalLift.matrixLift_star_mul_conserved
assert_no_sorry MatrixHorizontalLift.matrixLift_mul_star_conserved
assert_no_sorry MatrixHorizontalLift.matrixLift_mem_unitary
assert_no_sorry MatrixHorizontalLift.matrixLift_chained_exists
assert_no_sorry MatrixHorizontalLift.matrixLift_det_conserved
assert_no_sorry MatrixHorizontalLift.matrixLift_det_one
assert_no_sorry MatrixHorizontalLift.matrixLift_mem_specialUnitaryGroup
assert_no_sorry MatrixHorizontalLift.linftyOp_nnnorm_entry_le
assert_no_sorry MatrixHorizontalLift.hasDerivWithinAt_entry
assert_no_sorry MatrixHorizontalLift.matrixLift_mem_specialUnitaryGroup_of_hasDerivWithinAt
assert_no_sorry MatrixHorizontalLift.matrixLift_mul_const
assert_no_sorry MatrixHorizontalLift.matrixLift_eq_fundamental_mul
assert_no_sorry MatrixHorizontalLift.mul_left_bijective_of_mem_unitary
assert_no_sorry MatrixHorizontalLift.transport_comp
assert_no_sorry MatrixHorizontalLift.transport_mem_specialUnitaryGroup
assert_no_sorry MatrixHorizontalLift.exists_matrixLift_mem_specialUnitaryGroup
assert_no_sorry MatrixHorizontalLift.matrixLift_reverse
assert_no_sorry MatrixHorizontalLift.reverse_involutive
assert_no_sorry MatrixHorizontalLift.reverse_star_eq_neg
assert_no_sorry MatrixHorizontalLift.matrixLift_reverse_star_transport
assert_no_sorry MatrixHorizontalLift.concatCoeff
assert_no_sorry MatrixHorizontalLift.concatLift
assert_no_sorry MatrixHorizontalLift.concatLift_zero
assert_no_sorry MatrixHorizontalLift.concatLift_end
assert_no_sorry MatrixHorizontalLift.matrixLift_concat
assert_no_sorry MatrixHorizontalLift.RestsAtEnds
assert_no_sorry MatrixHorizontalLift.restsAtEnds_reverse
assert_no_sorry MatrixHorizontalLift.concatCoeff_eqOn_left
assert_no_sorry MatrixHorizontalLift.seam_agree_of_restsAtEnds
assert_no_sorry MatrixHorizontalLift.matrixLift_concat_Icc
assert_no_sorry MatrixHorizontalLift.matrixLift_reparam_cross
assert_no_sorry MatrixHorizontalLift.restScheduleDeriv_continuous
assert_no_sorry MatrixHorizontalLift.exists_restScheduleDeriv_nnbound
assert_no_sorry MatrixHorizontalLift.exists_restSchedule_bounded
end PhysProof

namespace PhysProof.MatrixHorizontalLift
assert_pure_kernel lipschitzWith_neg_mulLeft
assert_pure_kernel isPicardLindelof_neg_mulLeft
assert_pure_kernel matrixLift_exists
assert_pure_kernel matrixLift_unique
assert_pure_kernel lipschitzWith_conjugationField
assert_pure_kernel matrixLift_star_mul_conserved
assert_pure_kernel matrixLift_mul_star_conserved
assert_pure_kernel matrixLift_mem_unitary
assert_pure_kernel matrixLift_chained_exists
assert_pure_kernel matrixLift_det_conserved
assert_pure_kernel matrixLift_det_one
assert_pure_kernel matrixLift_mem_specialUnitaryGroup
assert_pure_kernel linftyOp_nnnorm_entry_le
assert_pure_kernel hasDerivWithinAt_entry
assert_pure_kernel matrixLift_mem_specialUnitaryGroup_of_hasDerivWithinAt
assert_pure_kernel matrixLift_mul_const
assert_pure_kernel matrixLift_eq_fundamental_mul
assert_pure_kernel mul_left_bijective_of_mem_unitary
assert_pure_kernel transport_comp
assert_pure_kernel transport_mem_specialUnitaryGroup
assert_pure_kernel exists_matrixLift_mem_specialUnitaryGroup
assert_pure_kernel matrixLift_reverse
assert_pure_kernel reverse_involutive
assert_pure_kernel reverse_star_eq_neg
assert_pure_kernel matrixLift_reverse_star_transport
assert_pure_kernel concatCoeff
assert_pure_kernel concatLift
assert_pure_kernel concatLift_zero
assert_pure_kernel concatLift_end
assert_pure_kernel matrixLift_concat
assert_pure_kernel RestsAtEnds
assert_pure_kernel restsAtEnds_reverse
assert_pure_kernel concatCoeff_eqOn_left
assert_pure_kernel seam_agree_of_restsAtEnds
assert_pure_kernel matrixLift_concat_Icc
assert_pure_kernel matrixLift_reparam_cross
assert_pure_kernel restScheduleDeriv_continuous
assert_pure_kernel exists_restScheduleDeriv_nnbound
assert_pure_kernel exists_restSchedule_bounded
end PhysProof.MatrixHorizontalLift
