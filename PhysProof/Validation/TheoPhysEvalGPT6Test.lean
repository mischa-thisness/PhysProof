import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! TheoPhysEval A3a: the Gaussian shear thermostat — Author: GPT-6-Astra, running through Codex, 2026-10-17. -/

noncomputable section

open scoped BigOperators

namespace PhysProof.TheoPhysEvalGPT6

def initialBeta (C0 C1 : ℝ) : ℝ := C1 + 2 * C0 ^ 2

def thermostatDenominator (C0 C1 t : ℝ) : ℝ :=
  1 + 2 * C0 * t + initialBeta C0 C1 * t ^ 2

def analyticAlpha (C0 C1 t : ℝ) : ℝ :=
  (C0 + initialBeta C0 C1 * t) / thermostatDenominator C0 C1 t

def analyticBeta (C0 C1 t : ℝ) : ℝ :=
  initialBeta C0 C1 / thermostatDenominator C0 C1 t

theorem denominator_hasDerivAt (C0 C1 t : ℝ) :
    HasDerivAt (thermostatDenominator C0 C1)
      (2 * (C0 + initialBeta C0 C1 * t)) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).add
    ((hasDerivAt_id t).const_mul (2 * C0))).add
      (((hasDerivAt_id t).pow 2).const_mul (initialBeta C0 C1))
  convert h using 1
  · rfl
  · simp only [id_eq]
    ring

theorem analyticAlpha_hasDerivAt (C0 C1 t : ℝ)
    (hD : thermostatDenominator C0 C1 t ≠ 0) :
    HasDerivAt (analyticAlpha C0 C1)
      (analyticBeta C0 C1 t - 2 * analyticAlpha C0 C1 t ^ 2) t := by
  have hN : HasDerivAt (fun s : ℝ => C0 + initialBeta C0 C1 * s)
      (initialBeta C0 C1) t := by
    convert ((hasDerivAt_id t).const_mul (initialBeta C0 C1)).const_add C0 using 1 <;>
      first | rfl | ring
  convert hN.div (denominator_hasDerivAt C0 C1 t) hD using 1
  · rfl
  · unfold analyticAlpha analyticBeta
    field_simp

theorem analyticBeta_hasDerivAt (C0 C1 t : ℝ)
    (hD : thermostatDenominator C0 C1 t ≠ 0) :
    HasDerivAt (analyticBeta C0 C1)
      (-2 * analyticAlpha C0 C1 t * analyticBeta C0 C1 t) t := by
  convert (hasDerivAt_const t (initialBeta C0 C1)).div
    (denominator_hasDerivAt C0 C1 t) hD using 1
  · rfl
  · unfold analyticAlpha analyticBeta
    field_simp
    ring

theorem analytic_initial_data (C0 C1 : ℝ) :
    analyticAlpha C0 C1 0 = C0 ∧
      analyticBeta C0 C1 0 = C1 + 2 * C0 ^ 2 := by
  simp [analyticAlpha, analyticBeta, thermostatDenominator, initialBeta]

theorem analyticAlpha_initial_derivative (C0 C1 : ℝ) :
    HasDerivAt (analyticAlpha C0 C1) C1 0 := by
  simpa [analyticAlpha, analyticBeta, thermostatDenominator, initialBeta] using
    analyticAlpha_hasDerivAt C0 C1 0 (by simp [thermostatDenominator])

theorem denominator_completed_square (C0 C1 t : ℝ) :
    thermostatDenominator C0 C1 t =
      (1 + C0 * t) ^ 2 + (C1 + C0 ^ 2) * t ^ 2 := by
  unfold thermostatDenominator initialBeta
  ring

theorem denominator_pos (C0 C1 : ℝ) (h : 0 < C1 + C0 ^ 2) (t : ℝ) :
    0 < thermostatDenominator C0 C1 t := by
  rw [denominator_completed_square]
  by_cases ht : t = 0
  · simp [ht]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h (sq_pos_of_ne_zero ht))

theorem a3a_exact_answer : analyticAlpha (3 / 4) (1 / 4) 2 = 7 / 19 := by
  norm_num [analyticAlpha, thermostatDenominator, initialBeta]

theorem a3a_denominator_pos (t : ℝ) :
    0 < thermostatDenominator (3 / 4) (1 / 4) t :=
  denominator_pos _ _ (by norm_num) t

theorem a3a_answer_bracket :
    (3684210526 : ℝ) / 10 ^ 10 < analyticAlpha (3 / 4) (1 / 4) 2 ∧
      analyticAlpha (3 / 4) (1 / 4) 2 < (3684210527 : ℝ) / 10 ^ 10 := by
  rw [a3a_exact_answer]
  norm_num

example : analyticAlpha (3 / 4) (1 / 4) 0 = 3 / 4 :=
  (analytic_initial_data _ _).1

example : HasDerivAt (analyticAlpha (3 / 4) (1 / 4)) (1 / 4) 0 :=
  analyticAlpha_initial_derivative _ _

example : analyticAlpha 0 0 2 = 0 := by
  norm_num [analyticAlpha, thermostatDenominator, initialBeta]

def thermostatVectorField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 - 2 * p.1 ^ 2, -2 * p.1 * p.2)

theorem thermostatVectorField_contDiff : ContDiff ℝ 1 thermostatVectorField := by
  unfold thermostatVectorField
  fun_prop

theorem thermostat_solution_unique (f g : ℝ → ℝ × ℝ) (T : ℝ)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (thermostatVectorField (f t)) t)
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (thermostatVectorField (g t)) t)
    (h0 : f 0 = g 0) : Set.EqOn f g (Set.Icc 0 T) := by
  have hfcont := HasDerivAt.continuousOn hf
  have hgcont := HasDerivAt.continuousOn hg
  have hcompact := (isCompact_Icc.image_of_continuousOn hfcont).union
    (isCompact_Icc.image_of_continuousOn hgcont)
  obtain ⟨r, hr⟩ := hcompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨K, hK⟩ := thermostatVectorField_contDiff.contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0 : ℝ × ℝ) r) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Icc_right
    (s := fun _ => Metric.closedBall (0 : ℝ × ℝ) r)
    (v := fun _ => thermostatVectorField) (K := K)
    (fun _ _ => hK) hfcont (fun t ht => (hf t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hr (Or.inl ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)) hgcont
    (fun t ht => (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hr (Or.inr ⟨t, Set.Ico_subset_Icc_self ht, rfl⟩)) h0

theorem analytic_solution_unique (C0 C1 T : ℝ) (f : ℝ → ℝ × ℝ)
    (hD : ∀ t ∈ Set.Icc 0 T, thermostatDenominator C0 C1 t ≠ 0)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (thermostatVectorField (f t)) t)
    (h0 : f 0 = (C0, initialBeta C0 C1)) :
    Set.EqOn f (fun t => (analyticAlpha C0 C1 t, analyticBeta C0 C1 t)) (Set.Icc 0 T) := by
  apply thermostat_solution_unique f _ T hf
  · intro t ht
    exact (analyticAlpha_hasDerivAt C0 C1 t (hD t ht)).prodMk
      (analyticBeta_hasDerivAt C0 C1 t (hD t ht))
  · simpa [analyticAlpha, analyticBeta, thermostatDenominator] using h0

theorem a3a_unique_answer (f : ℝ → ℝ × ℝ)
    (hf : ∀ t ∈ Set.Icc 0 2, HasDerivAt f (thermostatVectorField (f t)) t)
    (h0 : f 0 = (3 / 4, 11 / 8)) : (f 2).1 = 7 / 19 := by
  have h := analytic_solution_unique (3 / 4) (1 / 4) 2 f
    (fun t _ => ne_of_gt (a3a_denominator_pos t)) hf (by norm_num [initialBeta]; exact h0)
  have h2 := congrArg Prod.fst (h (by norm_num : (2 : ℝ) ∈ Set.Icc 0 2))
  exact h2.trans a3a_exact_answer

section ParticleMoments

variable {ι : Type*} [Fintype ι]

def weightedNormSq (w x y z : ι → ℝ) : ℝ :=
  ∑ i, w i * (x i ^ 2 + y i ^ 2 + z i ^ 2)

def shearMoment (w x y : ι → ℝ) : ℝ := ∑ i, w i * x i * y i

def transverseMoment (w y : ι → ℝ) : ℝ := ∑ i, w i * y i ^ 2

def particleAlpha (w : ι → ℝ) (γ : ℝ) (x y z : ι → ℝ) : ℝ :=
  -γ * shearMoment w x y / weightedNormSq w x y z

def particleBeta (w : ι → ℝ) (γ : ℝ) (x y z : ι → ℝ) : ℝ :=
  γ ^ 2 * transverseMoment w y / weightedNormSq w x y z

theorem weightedNormSq_hasDerivAt (w : ι → ℝ) (x y z : ι → ℝ → ℝ)
    (γ a t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (-γ * y i t - a * x i t) t)
    (hy : ∀ i, HasDerivAt (y i) (-a * y i t) t)
    (hz : ∀ i, HasDerivAt (z i) (-a * z i t) t) :
    HasDerivAt (fun s => weightedNormSq w (fun i => x i s) (fun i => y i s)
      (fun i => z i s))
      (-2 * γ * shearMoment w (fun i => x i t) (fun i => y i t) -
        2 * a * weightedNormSq w (fun i => x i t) (fun i => y i t)
          (fun i => z i t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((((hx i).pow 2).add ((hy i).pow 2)).add ((hz i).pow 2)).const_mul (w i))
  convert h using 1
  · rfl
  · simp only [weightedNormSq, shearMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring

theorem shearMoment_hasDerivAt (w : ι → ℝ) (x y : ι → ℝ → ℝ) (γ a t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (-γ * y i t - a * x i t) t)
    (hy : ∀ i, HasDerivAt (y i) (-a * y i t) t) :
    HasDerivAt (fun s => shearMoment w (fun i => x i s) (fun i => y i s))
      (-γ * transverseMoment w (fun i => y i t) -
        2 * a * shearMoment w (fun i => x i t) (fun i => y i t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hx i).const_mul (w i)).mul (hy i))
  convert h using 1
  · rfl
  · simp only [shearMoment, transverseMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem transverseMoment_hasDerivAt (w : ι → ℝ) (y : ι → ℝ → ℝ) (a t : ℝ)
    (hy : ∀ i, HasDerivAt (y i) (-a * y i t) t) :
    HasDerivAt (fun s => transverseMoment w (fun i => y i s))
      (-2 * a * transverseMoment w (fun i => y i t)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hy i).pow 2).const_mul (w i))
  convert h using 1
  · rfl
  · simp only [transverseMoment, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring

theorem gaussian_cancels_norm_rate (w x y z : ι → ℝ) (γ : ℝ)
    (hQ : weightedNormSq w x y z ≠ 0) :
    -2 * γ * shearMoment w x y -
      2 * particleAlpha w γ x y z * weightedNormSq w x y z = 0 := by
  unfold particleAlpha
  field_simp
  ring

theorem particle_thermostat_reduction (w : ι → ℝ) (x y z : ι → ℝ → ℝ)
    (γ a t : ℝ)
    (ha : a = particleAlpha w γ (fun i => x i t) (fun i => y i t) (fun i => z i t))
    (hQ : weightedNormSq w (fun i => x i t) (fun i => y i t) (fun i => z i t) ≠ 0)
    (hx : ∀ i, HasDerivAt (x i) (-γ * y i t - a * x i t) t)
    (hy : ∀ i, HasDerivAt (y i) (-a * y i t) t)
    (hz : ∀ i, HasDerivAt (z i) (-a * z i t) t) :
    HasDerivAt (fun s => weightedNormSq w (fun i => x i s) (fun i => y i s)
      (fun i => z i s)) 0 t ∧
    HasDerivAt (fun s => particleAlpha w γ (fun i => x i s) (fun i => y i s)
      (fun i => z i s))
      (particleBeta w γ (fun i => x i t) (fun i => y i t) (fun i => z i t) - 2 * a ^ 2) t ∧
    HasDerivAt (fun s => particleBeta w γ (fun i => x i s) (fun i => y i s)
      (fun i => z i s))
      (-2 * a * particleBeta w γ (fun i => x i t) (fun i => y i t)
        (fun i => z i t)) t := by
  have hN := weightedNormSq_hasDerivAt w x y z γ a t hx hy hz
  have hzero : -2 * γ * shearMoment w (fun i => x i t) (fun i => y i t) -
      2 * a * weightedNormSq w (fun i => x i t) (fun i => y i t)
        (fun i => z i t) = 0 := by
    rw [ha]
    exact gaussian_cancels_norm_rate w _ _ _ γ hQ
  rw [hzero] at hN
  refine ⟨hN, ?_, ?_⟩
  · have hS := (shearMoment_hasDerivAt w x y γ a t hx hy).const_mul (-γ)
    convert hS.div hN hQ using 1
    · rfl
    · rw [ha]
      unfold particleAlpha particleBeta
      field_simp
      ring
  · have hY := (transverseMoment_hasDerivAt w y a t hy).const_mul (γ ^ 2)
    convert hY.div hN hQ using 1
    · rfl
    · unfold particleBeta
      field_simp
      ring

theorem unnormalized_norm_expansion (w x y z : ι → ℝ) (γ t : ℝ) :
    weightedNormSq w (fun i => x i - γ * y i * t) y z =
      weightedNormSq w x y z - 2 * γ * shearMoment w x y * t +
        γ ^ 2 * transverseMoment w y * t ^ 2 := by
  simp only [weightedNormSq, shearMoment, transverseMoment, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem denominator_from_particle_moments (w x y z : ι → ℝ) (γ t : ℝ)
    (hQ : weightedNormSq w x y z ≠ 0) :
    thermostatDenominator (particleAlpha w γ x y z)
      (particleBeta w γ x y z - 2 * particleAlpha w γ x y z ^ 2) t =
      weightedNormSq w (fun i => x i - γ * y i * t) y z / weightedNormSq w x y z := by
  rw [unnormalized_norm_expansion]
  unfold thermostatDenominator initialBeta particleAlpha particleBeta
  field_simp
  ring

theorem a3a_particle_initial_witness :
    let w : Unit → ℝ := fun _ => 1
    let x : Unit → ℝ := fun _ => -3
    let y : Unit → ℝ := fun _ => 1
    let z : Unit → ℝ := fun _ => Real.sqrt 12
    weightedNormSq w x y z = 22 ∧
      particleAlpha w (11 / 2) x y z = 3 / 4 ∧
      particleBeta w (11 / 2) x y z - 2 * particleAlpha w (11 / 2) x y z ^ 2 = 1 / 4 := by
  norm_num [weightedNormSq, particleAlpha, particleBeta, shearMoment, transverseMoment,
    Real.sq_sqrt]

theorem a3a_particle_answer (w : ι → ℝ) (x y z : ι → ℝ → ℝ) (γ : ℝ)
    (hQ : ∀ t ∈ Set.Icc 0 2,
      weightedNormSq w (fun i => x i t) (fun i => y i t) (fun i => z i t) ≠ 0)
    (hx : ∀ t ∈ Set.Icc 0 2, ∀ i,
      HasDerivAt (x i) (-γ * y i t -
        particleAlpha w γ (fun j => x j t) (fun j => y j t) (fun j => z j t) * x i t) t)
    (hy : ∀ t ∈ Set.Icc 0 2, ∀ i,
      HasDerivAt (y i) (-particleAlpha w γ (fun j => x j t) (fun j => y j t)
        (fun j => z j t) * y i t) t)
    (hz : ∀ t ∈ Set.Icc 0 2, ∀ i,
      HasDerivAt (z i) (-particleAlpha w γ (fun j => x j t) (fun j => y j t)
        (fun j => z j t) * z i t) t)
    (h0 : particleAlpha w γ (fun i => x i 0) (fun i => y i 0) (fun i => z i 0) = 3 / 4)
    (hderiv0 : HasDerivAt (fun t => particleAlpha w γ (fun i => x i t)
      (fun i => y i t) (fun i => z i t)) (1 / 4) 0) :
    particleAlpha w γ (fun i => x i 2) (fun i => y i 2) (fun i => z i 2) = 7 / 19 := by
  let f : ℝ → ℝ × ℝ := fun t =>
    (particleAlpha w γ (fun i => x i t) (fun i => y i t) (fun i => z i t),
      particleBeta w γ (fun i => x i t) (fun i => y i t) (fun i => z i t))
  have hr t (ht : t ∈ Set.Icc (0 : ℝ) 2) :=
    particle_thermostat_reduction w x y z γ (f t).1 t rfl (hQ t ht)
      (hx t ht) (hy t ht) (hz t ht)
  have hf : ∀ t ∈ Set.Icc 0 2, HasDerivAt f (thermostatVectorField (f t)) t := by
    intro t ht
    exact (hr t ht).2.1.prodMk (hr t ht).2.2
  have hb := (hr 0 (by norm_num)).2.1.unique hderiv0
  have hb0 : (f 0).2 = 11 / 8 := by
    change (f 0).2 - 2 * (f 0).1 ^ 2 = 1 / 4 at hb
    change (f 0).1 = 3 / 4 at h0
    rw [h0] at hb
    linarith
  apply a3a_unique_answer f hf
  exact Prod.ext h0 hb0

end ParticleMoments

def normalizedCurvature (k : ℝ) : Prop := k = -1 ∨ k = 0 ∨ k = 1

theorem a11a_domain_mismatch : ¬ normalizedCurvature 3 ∧ ¬ normalizedCurvature 2 := by
  norm_num [normalizedCurvature]

def reducedCurvatureEquations (k ktilde V VBH ellSq radiusSq : ℝ) : Prop :=
  ellSq ≠ 0 ∧ radiusSq ≠ 0 ∧
    V - 2 * ktilde / radiusSq + VBH / radiusSq ^ 2 = 0 ∧
      2 * k / ellSq = V - VBH / radiusSq ^ 2

theorem reducedCurvatureEquations_of_polynomial (k ktilde V VBH radiusSq : ℝ)
    (hk : k ≠ 0) (hr : radiusSq ≠ 0) (hd : V * radiusSq - ktilde ≠ 0)
    (hp : V * radiusSq ^ 2 - 2 * ktilde * radiusSq + VBH = 0) :
    reducedCurvatureEquations k ktilde V VBH
      (k * radiusSq / (V * radiusSq - ktilde)) radiusSq := by
  refine ⟨div_ne_zero (mul_ne_zero hk hr) hd, hr, ?_, ?_⟩
  · field_simp
    nlinarith [hp]
  · field_simp
    nlinarith [hp]

def a11aRadiusSq : ℝ := (8 + 2 * Real.sqrt 13) / 3

def a11aEllSq : ℝ := 3 * a11aRadiusSq / ((3 / 4) * a11aRadiusSq - 2)

theorem a11a_selected_root_positive :
    0 < a11aRadiusSq ∧ 0 < (3 / 4) * a11aRadiusSq - 2 := by
  have hs : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  unfold a11aRadiusSq
  constructor <;> nlinarith

theorem a11a_real_coefficient_certificate :
    0 < a11aRadiusSq ∧ 0 < a11aEllSq ∧
      reducedCurvatureEquations 3 2 (3 / 4) 1 a11aEllSq a11aRadiusSq := by
  have hroot := a11a_selected_root_positive
  refine ⟨hroot.1, div_pos (mul_pos (by norm_num) hroot.1) hroot.2, ?_⟩
  apply reducedCurvatureEquations_of_polynomial 3 2 (3 / 4) 1 a11aRadiusSq
    (by norm_num) (ne_of_gt hroot.1) (ne_of_gt hroot.2)
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  unfold a11aRadiusSq
  nlinarith [hs]

theorem a11a_other_root_rejected :
    let r : ℝ := (8 - 2 * Real.sqrt 13) / 3
    0 < r ∧ 3 * r / ((3 / 4) * r - 2) < 0 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (13 : ℝ)
  have hsp : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < (8 - 2 * Real.sqrt 13) / 3 := by nlinarith
  have hd : (3 / 4) * ((8 - 2 * Real.sqrt 13) / 3) - 2 < 0 := by nlinarith
  exact ⟨hr, div_neg_of_pos_of_neg (mul_pos (by norm_num) hr) hd⟩

example : normalizedCurvature (-1) := Or.inl rfl

example : ¬ normalizedCurvature 3 := a11a_domain_mismatch.1

theorem a3a_frozen_thermostat_rejected :
    ¬ HasDerivAt (fun _ : ℝ => (3 / 4 : ℝ)) (1 / 4) 0 := by
  intro h
  have hbad := h.unique (hasDerivAt_const 0 (3 / 4 : ℝ))
  norm_num at hbad

theorem a3a_initial_value_as_answer_rejected : analyticAlpha (3 / 4) (1 / 4) 2 ≠ 3 / 4 := by
  rw [a3a_exact_answer]
  norm_num

def a3aFlowScale (t : ℝ) : ℝ :=
  (Real.sqrt (thermostatDenominator (3 / 4) (1 / 4) t))⁻¹

def a3aFlowX (t : ℝ) : ℝ := (-3 - (11 / 2) * t) * a3aFlowScale t

def a3aFlowY (t : ℝ) : ℝ := a3aFlowScale t

def a3aFlowZ (t : ℝ) : ℝ := Real.sqrt 12 * a3aFlowScale t

def a3aFlowAlpha (t : ℝ) : ℝ :=
  particleAlpha (fun _ : Unit => 1) (11 / 2)
    (fun _ => a3aFlowX t) (fun _ => a3aFlowY t) (fun _ => a3aFlowZ t)

theorem a3aFlowScale_sq (t : ℝ) :
    a3aFlowScale t ^ 2 = 1 / thermostatDenominator (3 / 4) (1 / 4) t := by
  unfold a3aFlowScale
  rw [inv_pow, Real.sq_sqrt (le_of_lt (a3a_denominator_pos t))]
  exact (one_div _).symm

theorem a3a_flow_norm (t : ℝ) :
    weightedNormSq (fun _ : Unit => 1) (fun _ => a3aFlowX t)
      (fun _ => a3aFlowY t) (fun _ => a3aFlowZ t) = 22 := by
  simp only [weightedNormSq, Finset.univ_unique, Finset.sum_singleton, one_mul,
    a3aFlowX, a3aFlowY, a3aFlowZ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  calc
    _ = 22 * thermostatDenominator (3 / 4) (1 / 4) t * a3aFlowScale t ^ 2 := by
      unfold thermostatDenominator initialBeta
      ring
    _ = 22 := by
      rw [a3aFlowScale_sq]
      rw [mul_assoc, mul_one_div_cancel (ne_of_gt (a3a_denominator_pos t)), mul_one]

theorem a3a_flow_alpha (t : ℝ) : a3aFlowAlpha t = analyticAlpha (3 / 4) (1 / 4) t := by
  unfold a3aFlowAlpha particleAlpha
  rw [a3a_flow_norm]
  simp only [shearMoment, Finset.univ_unique, Finset.sum_singleton, one_mul,
    a3aFlowX, a3aFlowY]
  rw [mul_assoc, ← pow_two, a3aFlowScale_sq]
  unfold analyticAlpha initialBeta
  ring

theorem a3aFlowScale_hasDerivAt (t : ℝ) :
    HasDerivAt a3aFlowScale (-analyticAlpha (3 / 4) (1 / 4) t * a3aFlowScale t) t := by
  have hD := a3a_denominator_pos t
  have hs : Real.sqrt (thermostatDenominator (3 / 4) (1 / 4) t) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hD)
  have h := ((denominator_hasDerivAt (3 / 4) (1 / 4) t).sqrt (ne_of_gt hD)).inv hs
  convert h using 1
  · rfl
  · unfold analyticAlpha a3aFlowScale
    have hsq := Real.sq_sqrt (le_of_lt hD)
    field_simp
    rw [hsq]

theorem a3a_flow_component_equations (t : ℝ) :
    HasDerivAt a3aFlowX (-(11 / 2) * a3aFlowY t - a3aFlowAlpha t * a3aFlowX t) t ∧
    HasDerivAt a3aFlowY (-a3aFlowAlpha t * a3aFlowY t) t ∧
    HasDerivAt a3aFlowZ (-a3aFlowAlpha t * a3aFlowZ t) t := by
  rw [a3a_flow_alpha]
  have hs := a3aFlowScale_hasDerivAt t
  refine ⟨?_, hs, ?_⟩
  · have hn : HasDerivAt (fun s : ℝ => -3 - (11 / 2) * s) (-(11 / 2)) t := by
      convert (hasDerivAt_const t (-3 : ℝ)).sub ((hasDerivAt_id t).const_mul (11 / 2)) using 1 <;>
        first | rfl | ring
    convert hn.mul hs using 1
    · rfl
    · unfold a3aFlowX a3aFlowY
      ring
  · convert hs.const_mul (Real.sqrt 12) using 1
    · rfl
    · unfold a3aFlowZ
      ring

theorem a3a_flow_initial_data :
    a3aFlowAlpha 0 = 3 / 4 ∧ HasDerivAt a3aFlowAlpha (1 / 4) 0 := by
  refine ⟨?_, ?_⟩
  · rw [a3a_flow_alpha]
    exact (analytic_initial_data _ _).1
  · have heq : a3aFlowAlpha = analyticAlpha (3 / 4) (1 / 4) := funext a3a_flow_alpha
    rw [heq]
    exact analyticAlpha_initial_derivative _ _

theorem a3a_global_flow_witness :
    (∀ t, weightedNormSq (fun _ : Unit => 1) (fun _ => a3aFlowX t)
      (fun _ => a3aFlowY t) (fun _ => a3aFlowZ t) = 22) ∧
    (∀ t, HasDerivAt a3aFlowX
      (-(11 / 2) * a3aFlowY t - a3aFlowAlpha t * a3aFlowX t) t ∧
      HasDerivAt a3aFlowY (-a3aFlowAlpha t * a3aFlowY t) t ∧
      HasDerivAt a3aFlowZ (-a3aFlowAlpha t * a3aFlowZ t) t) ∧
    a3aFlowAlpha 0 = 3 / 4 ∧ HasDerivAt a3aFlowAlpha (1 / 4) 0 :=
  ⟨a3a_flow_norm, a3a_flow_component_equations, a3a_flow_initial_data⟩

theorem a3a_global_flow_answer : a3aFlowAlpha 2 = 7 / 19 := by
  apply a3a_particle_answer (fun _ : Unit => 1) (fun _ => a3aFlowX)
    (fun _ => a3aFlowY) (fun _ => a3aFlowZ) (11 / 2)
  · intro t _
    rw [a3a_flow_norm]
    norm_num
  · intro t _ _
    exact (a3a_flow_component_equations t).1
  · intro t _ _
    exact (a3a_flow_component_equations t).2.1
  · intro t _ _
    exact (a3a_flow_component_equations t).2.2
  · exact a3a_flow_initial_data.1
  · exact a3a_flow_initial_data.2

def a2dPayoffMatrix : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1 / 2, 1], ![0, 1, 0], ![0, 0, 1]]

def a2dSimplex (p : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def a2dExpectedPayoff (p q : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * a2dPayoffMatrix i j * q j

def a2dPStar : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]

def a2dQStar : Fin 3 → ℝ := ![1 / 3, 2 / 3, 0]

theorem a2d_payoff_expansion (p q : Fin 3 → ℝ) :
    a2dExpectedPayoff p q =
      p 0 * (q 0 + q 1 / 2 + q 2) + p 1 * q 1 + p 2 * q 2 := by
  simp [a2dExpectedPayoff, a2dPayoffMatrix, Fin.sum_univ_succ]
  ring

theorem a2d_strategy_witnesses : a2dSimplex a2dPStar ∧ a2dSimplex a2dQStar := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [a2dPStar]
    · norm_num [a2dPStar, Fin.sum_univ_succ]
  · constructor
    · intro i
      fin_cases i <;> norm_num [a2dQStar]
    · norm_num [a2dQStar, Fin.sum_univ_succ]

theorem a2d_maximizer_constant_payoff (q : Fin 3 → ℝ) (hq : a2dSimplex q) :
    a2dExpectedPayoff a2dPStar q = 2 / 3 := by
  have hsum : q 0 + q 1 + q 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hq.2
  rw [a2d_payoff_expansion]
  simp only [a2dPStar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_mul, add_zero]
  linarith

theorem a2d_minimizer_upper_bound (p : Fin 3 → ℝ) (hp : a2dSimplex p) :
    a2dExpectedPayoff p a2dQStar ≤ 2 / 3 := by
  have hsum : p 0 + p 1 + p 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp.2
  have hnonneg := hp.1 2
  rw [a2d_payoff_expansion]
  change p 0 * ((1 : ℝ) / 3 + (2 / 3) / 2 + 0) +
    p 1 * (2 / 3) + p 2 * 0 ≤ 2 / 3
  linarith

theorem a2d_saddle_certificate :
    a2dSimplex a2dPStar ∧ a2dSimplex a2dQStar ∧
    a2dExpectedPayoff a2dPStar a2dQStar = 2 / 3 ∧
    (∀ q, a2dSimplex q → a2dExpectedPayoff a2dPStar q = 2 / 3) ∧
    (∀ p, a2dSimplex p → a2dExpectedPayoff p a2dQStar ≤ 2 / 3) := by
  exact ⟨a2d_strategy_witnesses.1, a2d_strategy_witnesses.2,
    a2d_maximizer_constant_payoff _ a2d_strategy_witnesses.2,
    a2d_maximizer_constant_payoff, a2d_minimizer_upper_bound⟩

example : a2dExpectedPayoff a2dPStar a2dQStar = 2 / 3 :=
  a2d_saddle_certificate.2.2.1

theorem a3a_global_flow_bracket_matches_derived :
    a3aFlowAlpha 2 = analyticAlpha (3 / 4) (1 / 4) 2 ∧
    a3aFlowAlpha 2 = 7 / 19 ∧
    (3684210526 : ℝ) / 10 ^ 10 < a3aFlowAlpha 2 ∧
      a3aFlowAlpha 2 < (3684210527 : ℝ) / 10 ^ 10 := by
  rw [a3a_flow_alpha 2]
  exact ⟨rfl, a3a_exact_answer, a3a_answer_bracket.1, a3a_answer_bracket.2⟩

theorem a11a_and_a2d_certificates_matches_derived :
    a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 ∧
    reducedCurvatureEquations 3 2 (3 / 4) 1 a11aEllSq a11aRadiusSq ∧
    a2dExpectedPayoff a2dPStar a2dQStar = 2 / 3 := by
  refine ⟨?_, a11a_real_coefficient_certificate.2.2, a2d_saddle_certificate.2.2.1⟩
  have hden : (3 / 4) * a11aRadiusSq - 2 ≠ 0 := ne_of_gt a11a_selected_root_positive.2
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  unfold a11aEllSq
  rw [div_eq_iff hden]
  unfold a11aRadiusSq
  nlinarith [hs]

theorem tpe_gpt6_w7_a3a_moments_and_trajectory_matches_derived :
    (∀ t : ℝ, weightedNormSq (fun _ : Unit => 1) (fun _ => a3aFlowX t)
      (fun _ => a3aFlowY t) (fun _ => a3aFlowZ t) = 22) ∧
    a3aFlowAlpha 0 = 3 / 4 ∧
    a3aFlowAlpha 1 = 17 / 31 ∧
    a3aFlowAlpha 2 = 7 / 19 ∧
    analyticBeta (3 / 4) (1 / 4) 0 = 11 / 8 ∧
    analyticBeta (3 / 4) (1 / 4) 2 = 11 / 76 := by
  refine ⟨a3a_flow_norm, a3a_flow_initial_data.1, ?_, a3a_global_flow_answer, ?_, ?_⟩
  · rw [a3a_flow_alpha]
    norm_num [analyticAlpha, thermostatDenominator, initialBeta]
  · norm_num [analyticBeta, thermostatDenominator, initialBeta]
  · norm_num [analyticBeta, thermostatDenominator, initialBeta]

theorem tpe_gpt6_w7_a11a_root_selection_and_a2d_bounds_matches_derived :
    (14 / 3 : ℝ) < a11aRadiusSq ∧ a11aRadiusSq < 16 / 3 ∧
    0 < a11aEllSq ∧
    (¬ normalizedCurvature 3 ∧ ¬ normalizedCurvature 2) ∧
    (∀ q, a2dSimplex q → a2dExpectedPayoff a2dPStar q = 2 / 3) ∧
    (∀ p, a2dSimplex p → a2dExpectedPayoff p a2dQStar ≤ 2 / 3) := by
  have h3 : (3 : ℝ) < Real.sqrt 13 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h4 : Real.sqrt 13 < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, a11a_real_coefficient_certificate.2.1, a11a_domain_mismatch,
    a2d_maximizer_constant_payoff, a2d_minimizer_upper_bound⟩
  · unfold a11aRadiusSq; linarith
  · unfold a11aRadiusSq; linarith

theorem tpe_gpt6_s989_a3a_denominator_and_invariant_product_matches_derived :
    initialBeta (3 / 4) (1 / 4) = 11 / 8 ∧
    thermostatDenominator (3 / 4) (1 / 4) 0 = 1 ∧
    thermostatDenominator (3 / 4) (1 / 4) 1 = 31 / 8 ∧
    thermostatDenominator (3 / 4) (1 / 4) 2 = 19 / 2 ∧
    a3aFlowScale 2 ^ 2 = 2 / 19 ∧
    analyticBeta (3 / 4) (1 / 4) 1 = 11 / 31 ∧
    (∀ t : ℝ,
      analyticBeta (3 / 4) (1 / 4) t * thermostatDenominator (3 / 4) (1 / 4) t = 11 / 8) := by
  refine ⟨by norm_num [initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 2]; norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    fun t => ?_⟩
  have hD : thermostatDenominator (3 / 4) (1 / 4) t ≠ 0 := ne_of_gt (a3a_denominator_pos t)
  unfold analyticBeta
  rw [div_mul_cancel₀ _ hD]
  norm_num [initialBeta]

theorem tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived :
    (108 / 13 : ℝ) < a11aEllSq ∧ a11aEllSq < 332 / 39 ∧
    (∀ p : Fin 3 → ℝ, a2dExpectedPayoff p a2dQStar = (2 / 3) * (p 0 + p 1)) ∧
    ¬ HasDerivAt (fun _ : ℝ => (3 / 4 : ℝ)) (1 / 4) 0 ∧
    analyticAlpha (3 / 4) (1 / 4) 2 ≠ 3 / 4 := by
  have hlo : (7 / 2 : ℝ) < Real.sqrt 13 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 13 < 11 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hell := a11a_and_a2d_certificates_matches_derived.1
  refine ⟨by linarith, by linarith, fun p => ?_,
    a3a_frozen_thermostat_rejected, a3a_initial_value_as_answer_rejected⟩
  rw [a2d_payoff_expansion]
  change p 0 * ((1 : ℝ) / 3 + (2 / 3) / 2 + 0) +
    p 1 * (2 / 3) + p 2 * 0 = (2 / 3) * (p 0 + p 1)
  ring

theorem tpe_gpt6_w15_a3a_linear_invariant_and_particle_ratios_matches_derived :
    (∀ C0 C1 t : ℝ,
      analyticAlpha C0 C1 t - t * analyticBeta C0 C1 t =
        C0 / thermostatDenominator C0 C1 t) ∧
    (∀ t : ℝ,
      11 * (analyticAlpha (3 / 4) (1 / 4) t - t * analyticBeta (3 / 4) (1 / 4) t) =
        6 * analyticBeta (3 / 4) (1 / 4) t) ∧
    (∀ t : ℝ,
      a3aFlowX t = (-3 - (11 / 2) * t) * a3aFlowY t ∧
      a3aFlowZ t ^ 2 = 12 * a3aFlowY t ^ 2) ∧
    thermostatDenominator (3 / 4) (1 / 4) 3 = 143 / 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 3 = 3 / 11 ∧
    analyticBeta (3 / 4) (1 / 4) 3 = 1 / 13 ∧
    a3aFlowScale 1 ^ 2 = 8 / 31 := by
  refine ⟨fun C0 C1 t => by unfold analyticAlpha analyticBeta; ring,
    fun t => by unfold analyticAlpha analyticBeta initialBeta; ring,
    fun t => ⟨rfl, by
      unfold a3aFlowZ a3aFlowY
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]⟩,
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 1]; norm_num [thermostatDenominator, initialBeta]⟩

theorem tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived :
    3 * a11aRadiusSq ^ 2 - 16 * a11aRadiusSq + 4 = 0 ∧
    13 * a11aEllSq = 24 * a11aRadiusSq - 12 ∧
    13 * a11aEllSq ^ 2 - 104 * a11aEllSq - 48 = 0 ∧
    (∀ p : Fin 3 → ℝ, a2dSimplex p →
      2 / 3 - a2dExpectedPayoff p a2dQStar = (2 / 3) * p 2) ∧
    (∀ q : Fin 3 → ℝ,
      a2dExpectedPayoff a2dPStar q = (2 / 3) * (q 0 + q 1 + q 2)) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hell : a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 :=
    a11a_and_a2d_certificates_matches_derived.1
  have hcol := tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived.2.2.1
  refine ⟨by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; unfold a11aRadiusSq; ring,
    by rw [hell]; nlinarith [hs],
    fun p hp => ?_,
    fun q => ?_⟩
  · have hsum : p 0 + p 1 + p 2 = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hp.2
    rw [hcol p]
    linarith
  · rw [a2d_payoff_expansion]
    simp only [a2dPStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    ring

theorem tpe_gpt6_s997_a3a_four_and_five_step_and_scale_decay_matches_derived :
    thermostatDenominator (3 / 4) (1 / 4) 4 = 29 ∧
    analyticAlpha (3 / 4) (1 / 4) 4 = 25 / 116 ∧
    analyticBeta (3 / 4) (1 / 4) 4 = 11 / 232 ∧
    thermostatDenominator (3 / 4) (1 / 4) 5 = 343 / 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 5 = 61 / 343 ∧
    a3aFlowScale 4 ^ 2 = 1 / 29 ∧
    a3aFlowScale 5 ^ 2 = 8 / 343 ∧
    analyticAlpha (3 / 4) (1 / 4) 5 < analyticAlpha (3 / 4) (1 / 4) 4 ∧
    analyticAlpha (3 / 4) (1 / 4) 4 < analyticAlpha (3 / 4) (1 / 4) 3 ∧
    (0.215517 : ℝ) < analyticAlpha (3 / 4) (1 / 4) 4 ∧
    analyticAlpha (3 / 4) (1 / 4) 4 < 0.215518 := by
  refine ⟨by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 4]; norm_num [thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 5]; norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta]⟩

theorem tpe_gpt6_s997_a11a_vieta_relations_and_a2d_pure_columns_matches_derived :
    a11aRadiusSq + (8 - 2 * Real.sqrt 13) / 3 = 16 / 3 ∧
    a11aRadiusSq * ((8 - 2 * Real.sqrt 13) / 3) = 4 / 3 ∧
    a11aEllSq + (4 - 16 * Real.sqrt 13 / 13) = 8 ∧
    a11aEllSq * (4 - 16 * Real.sqrt 13 / 13) = -48 / 13 ∧
    a2dExpectedPayoff a2dPStar ![1, 0, 0] = 2 / 3 ∧
    a2dExpectedPayoff a2dPStar ![0, 1, 0] = 2 / 3 ∧
    a2dExpectedPayoff a2dPStar ![0, 0, 1] = 2 / 3 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hell : a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 :=
    a11a_and_a2d_certificates_matches_derived.1
  have hrow := tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived.2.2.2.2
  refine ⟨by unfold a11aRadiusSq; ring,
    by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; ring,
    by rw [hell]; nlinarith [hs],
    by rw [hrow]; simp,
    by rw [hrow]; simp,
    by rw [hrow]; simp⟩

theorem tpe_gpt6_s1001_a3a_six_and_seven_step_and_scale_decay_matches_derived :
    thermostatDenominator (3 / 4) (1 / 4) 6 = 119 / 2 ∧
    analyticAlpha (3 / 4) (1 / 4) 6 = 18 / 119 ∧
    analyticBeta (3 / 4) (1 / 4) 6 = 11 / 476 ∧
    thermostatDenominator (3 / 4) (1 / 4) 7 = 631 / 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 7 = 83 / 631 ∧
    a3aFlowScale 6 ^ 2 = 2 / 119 ∧
    a3aFlowScale 7 ^ 2 = 8 / 631 ∧
    analyticAlpha (3 / 4) (1 / 4) 7 < analyticAlpha (3 / 4) (1 / 4) 6 ∧
    analyticAlpha (3 / 4) (1 / 4) 6 < analyticAlpha (3 / 4) (1 / 4) 5 ∧
    (0.151260 : ℝ) < analyticAlpha (3 / 4) (1 / 4) 6 ∧
    analyticAlpha (3 / 4) (1 / 4) 6 < 0.151261 := by
  refine ⟨by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 6]; norm_num [thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 7]; norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta]⟩

theorem tpe_gpt6_s1001_a11a_discriminant_and_a2d_pure_rows_matches_derived :
    a11aRadiusSq - (8 - 2 * Real.sqrt 13) / 3 = 4 * Real.sqrt 13 / 3 ∧
    (a11aRadiusSq - (8 - 2 * Real.sqrt 13) / 3) ^ 2 = 208 / 9 ∧
    a11aEllSq - (4 - 16 * Real.sqrt 13 / 13) = 32 * Real.sqrt 13 / 13 ∧
    (a11aEllSq - (4 - 16 * Real.sqrt 13 / 13)) ^ 2 = 1024 / 13 ∧
    a2dExpectedPayoff ![1, 0, 0] a2dQStar = 2 / 3 ∧
    a2dExpectedPayoff ![0, 1, 0] a2dQStar = 2 / 3 ∧
    a2dExpectedPayoff ![0, 0, 1] a2dQStar = 0 ∧
    a2dExpectedPayoff a2dPStar a2dQStar = 2 / 3 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hell : a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 :=
    a11a_and_a2d_certificates_matches_derived.1
  have hcol := tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived.2.2.1
  refine ⟨by unfold a11aRadiusSq; ring,
    by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; ring,
    by rw [hell]; nlinarith [hs],
    by rw [hcol]; simp,
    by rw [hcol]; simp,
    by rw [hcol]; simp,
    by rw [hcol]; simp [a2dPStar]; norm_num⟩

theorem tpe_gpt6_s1005_a3a_eight_and_nine_step_and_alpha7_bracket_matches_derived :
    analyticBeta (3 / 4) (1 / 4) 7 = 11 / 631 ∧
    thermostatDenominator (3 / 4) (1 / 4) 8 = 101 ∧
    analyticAlpha (3 / 4) (1 / 4) 8 = 47 / 404 ∧
    analyticBeta (3 / 4) (1 / 4) 8 = 11 / 808 ∧
    thermostatDenominator (3 / 4) (1 / 4) 9 = 1007 / 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 9 = 105 / 1007 ∧
    a3aFlowScale 8 ^ 2 = 1 / 101 ∧
    a3aFlowScale 9 ^ 2 = 8 / 1007 ∧
    analyticAlpha (3 / 4) (1 / 4) 9 < analyticAlpha (3 / 4) (1 / 4) 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 8 < analyticAlpha (3 / 4) (1 / 4) 7 ∧
    (0.131537 : ℝ) < analyticAlpha (3 / 4) (1 / 4) 7 ∧
    analyticAlpha (3 / 4) (1 / 4) 7 < 0.131538 := by
  refine ⟨by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 8]; norm_num [thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 9]; norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta]⟩

theorem tpe_gpt6_s1005_a11a_sum_of_squares_and_a2d_equal_first_two_matches_derived :
    a11aRadiusSq ^ 2 + ((8 - 2 * Real.sqrt 13) / 3) ^ 2 = 232 / 9 ∧
    a11aEllSq ^ 2 + (4 - 16 * Real.sqrt 13 / 13) ^ 2 = 928 / 13 ∧
    (3 * a11aRadiusSq - 8) ^ 2 = 52 ∧
    (13 * a11aEllSq - 52) ^ 2 = 3328 ∧
    (∀ p : Fin 3 → ℝ, a2dSimplex p → p 2 = 0 →
      a2dExpectedPayoff p a2dQStar = 2 / 3) ∧
    a2dExpectedPayoff ![1 / 3, 1 / 3, 1 / 3] a2dQStar = 4 / 9 ∧
    a2dExpectedPayoff a2dPStar ![1 / 3, 1 / 3, 1 / 3] = 2 / 3 ∧
    a2dExpectedPayoff ![1 / 3, 1 / 3, 1 / 3] a2dQStar <
      a2dExpectedPayoff a2dPStar a2dQStar := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hell : a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 :=
    a11a_and_a2d_certificates_matches_derived.1
  have hslack := tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived.2.2.2.1
  have hcol := tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived.2.2.1
  have hrow := tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived.2.2.2.2
  have hsaddle := tpe_gpt6_s1001_a11a_discriminant_and_a2d_pure_rows_matches_derived.2.2.2.2.2.2.2
  refine ⟨by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; nlinarith [hs],
    by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; nlinarith [hs],
    fun p hp hp2 => by have h := hslack p hp; linarith,
    by rw [hcol]; simp; norm_num,
    by rw [hrow]; simp; norm_num,
    by rw [hcol, hsaddle]; simp; norm_num⟩

theorem tpe_gpt6_s1009_a3a_ten_step_matches_derived :
    analyticBeta (3 / 4) (1 / 4) 9 = 11 / 1007 ∧
    thermostatDenominator (3 / 4) (1 / 4) 10 = 307 / 2 ∧
    analyticAlpha (3 / 4) (1 / 4) 10 = 29 / 307 ∧
    analyticBeta (3 / 4) (1 / 4) 10 = 11 / 1228 ∧
    a3aFlowScale 10 ^ 2 = 2 / 307 ∧
    analyticAlpha (3 / 4) (1 / 4) 10 < analyticAlpha (3 / 4) (1 / 4) 9 ∧
    analyticAlpha (3 / 4) (1 / 4) 9 < analyticAlpha (3 / 4) (1 / 4) 8 ∧
    (0.116336 : ℝ) < analyticAlpha (3 / 4) (1 / 4) 8 ∧
    analyticAlpha (3 / 4) (1 / 4) 8 < 0.116337 := by
  refine ⟨by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticBeta, thermostatDenominator, initialBeta],
    by rw [a3aFlowScale_sq 10]; norm_num [thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta],
    by norm_num [analyticAlpha, thermostatDenominator, initialBeta]⟩

theorem tpe_gpt6_s1009_a11a_inv_a2d_matches_derived :
    3 * a11aRadiusSq * ((8 - 2 * Real.sqrt 13) / 3) = 4 ∧
    13 * a11aEllSq * (4 - 16 * Real.sqrt 13 / 13) = -48 ∧
    3 * a11aRadiusSq * (16 / 3 - a11aRadiusSq) = 4 ∧
    13 * a11aEllSq * (8 - a11aEllSq) = -48 ∧
    a2dExpectedPayoff ![1 / 2, 1 / 2, 0] a2dQStar = 2 / 3 ∧
    a2dExpectedPayoff ![1 / 2, 0, 1 / 2] a2dQStar = 1 / 3 ∧
    a2dExpectedPayoff ![0, 1 / 2, 1 / 2] a2dQStar = 1 / 3 ∧
    a2dExpectedPayoff a2dPStar ![1 / 2, 1 / 2, 0] = 2 / 3 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hell : a11aEllSq = 4 + 16 * Real.sqrt 13 / 13 :=
    a11a_and_a2d_certificates_matches_derived.1
  have hcol := tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived.2.2.1
  have hrow := tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived.2.2.2.2
  refine ⟨by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; nlinarith [hs],
    by unfold a11aRadiusSq; nlinarith [hs],
    by rw [hell]; nlinarith [hs],
    by rw [hcol]; simp; norm_num,
    by rw [hcol]; simp; norm_num,
    by rw [hcol]; simp; norm_num,
    by rw [hrow]; simp; norm_num⟩

assert_no_sorry denominator_hasDerivAt
assert_pure_kernel denominator_hasDerivAt
assert_no_sorry analyticAlpha_hasDerivAt
assert_pure_kernel analyticAlpha_hasDerivAt
assert_no_sorry analyticBeta_hasDerivAt
assert_pure_kernel analyticBeta_hasDerivAt
assert_no_sorry analytic_initial_data
assert_pure_kernel analytic_initial_data
assert_no_sorry analyticAlpha_initial_derivative
assert_pure_kernel analyticAlpha_initial_derivative
assert_no_sorry denominator_completed_square
assert_pure_kernel denominator_completed_square
assert_no_sorry denominator_pos
assert_pure_kernel denominator_pos
assert_no_sorry a3a_exact_answer
assert_pure_kernel a3a_exact_answer
assert_no_sorry a3a_denominator_pos
assert_pure_kernel a3a_denominator_pos
assert_no_sorry a3a_answer_bracket
assert_pure_kernel a3a_answer_bracket
assert_no_sorry thermostatVectorField_contDiff
assert_pure_kernel thermostatVectorField_contDiff
assert_no_sorry thermostat_solution_unique
assert_pure_kernel thermostat_solution_unique
assert_no_sorry analytic_solution_unique
assert_pure_kernel analytic_solution_unique
assert_no_sorry a3a_unique_answer
assert_pure_kernel a3a_unique_answer
assert_no_sorry weightedNormSq_hasDerivAt
assert_pure_kernel weightedNormSq_hasDerivAt
assert_no_sorry shearMoment_hasDerivAt
assert_pure_kernel shearMoment_hasDerivAt
assert_no_sorry transverseMoment_hasDerivAt
assert_pure_kernel transverseMoment_hasDerivAt
assert_no_sorry gaussian_cancels_norm_rate
assert_pure_kernel gaussian_cancels_norm_rate
assert_no_sorry particle_thermostat_reduction
assert_pure_kernel particle_thermostat_reduction
assert_no_sorry unnormalized_norm_expansion
assert_pure_kernel unnormalized_norm_expansion
assert_no_sorry denominator_from_particle_moments
assert_pure_kernel denominator_from_particle_moments
assert_no_sorry a3a_particle_initial_witness
assert_pure_kernel a3a_particle_initial_witness
assert_no_sorry a3a_particle_answer
assert_pure_kernel a3a_particle_answer
assert_no_sorry a11a_domain_mismatch
assert_pure_kernel a11a_domain_mismatch
assert_no_sorry reducedCurvatureEquations_of_polynomial
assert_pure_kernel reducedCurvatureEquations_of_polynomial
assert_no_sorry a11a_selected_root_positive
assert_pure_kernel a11a_selected_root_positive
assert_no_sorry a11a_real_coefficient_certificate
assert_pure_kernel a11a_real_coefficient_certificate
assert_no_sorry a11a_other_root_rejected
assert_pure_kernel a11a_other_root_rejected
assert_no_sorry a3a_frozen_thermostat_rejected
assert_pure_kernel a3a_frozen_thermostat_rejected
assert_no_sorry a3a_initial_value_as_answer_rejected
assert_pure_kernel a3a_initial_value_as_answer_rejected

assert_no_sorry a3aFlowScale_sq
assert_pure_kernel a3aFlowScale_sq
assert_no_sorry a3a_flow_norm
assert_pure_kernel a3a_flow_norm
assert_no_sorry a3a_flow_alpha
assert_pure_kernel a3a_flow_alpha
assert_no_sorry a3aFlowScale_hasDerivAt
assert_pure_kernel a3aFlowScale_hasDerivAt
assert_no_sorry a3a_flow_component_equations
assert_pure_kernel a3a_flow_component_equations
assert_no_sorry a3a_flow_initial_data
assert_pure_kernel a3a_flow_initial_data
assert_no_sorry a3a_global_flow_witness
assert_pure_kernel a3a_global_flow_witness
assert_no_sorry a3a_global_flow_answer
assert_pure_kernel a3a_global_flow_answer

assert_no_sorry a2d_payoff_expansion
assert_pure_kernel a2d_payoff_expansion
assert_no_sorry a2d_strategy_witnesses
assert_pure_kernel a2d_strategy_witnesses
assert_no_sorry a2d_maximizer_constant_payoff
assert_pure_kernel a2d_maximizer_constant_payoff
assert_no_sorry a2d_minimizer_upper_bound
assert_pure_kernel a2d_minimizer_upper_bound
assert_no_sorry a2d_saddle_certificate
assert_pure_kernel a2d_saddle_certificate
assert_no_sorry a3a_global_flow_bracket_matches_derived
assert_pure_kernel a3a_global_flow_bracket_matches_derived
assert_no_sorry a11a_and_a2d_certificates_matches_derived
assert_pure_kernel a11a_and_a2d_certificates_matches_derived
assert_no_sorry tpe_gpt6_w7_a3a_moments_and_trajectory_matches_derived
assert_pure_kernel tpe_gpt6_w7_a3a_moments_and_trajectory_matches_derived
assert_no_sorry tpe_gpt6_w7_a11a_root_selection_and_a2d_bounds_matches_derived
assert_pure_kernel tpe_gpt6_w7_a11a_root_selection_and_a2d_bounds_matches_derived
assert_no_sorry tpe_gpt6_s989_a3a_denominator_and_invariant_product_matches_derived
assert_pure_kernel tpe_gpt6_s989_a3a_denominator_and_invariant_product_matches_derived
assert_no_sorry tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived
assert_pure_kernel tpe_gpt6_s989_a11a_ell_bounds_and_a2d_column_payoff_matches_derived
assert_no_sorry tpe_gpt6_w15_a3a_linear_invariant_and_particle_ratios_matches_derived
assert_pure_kernel tpe_gpt6_w15_a3a_linear_invariant_and_particle_ratios_matches_derived
assert_no_sorry tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived
assert_pure_kernel tpe_gpt6_w15_a11a_minimal_polynomials_and_a2d_simplex_slack_matches_derived
assert_no_sorry tpe_gpt6_s997_a3a_four_and_five_step_and_scale_decay_matches_derived
assert_pure_kernel tpe_gpt6_s997_a3a_four_and_five_step_and_scale_decay_matches_derived
assert_no_sorry tpe_gpt6_s997_a11a_vieta_relations_and_a2d_pure_columns_matches_derived
assert_pure_kernel tpe_gpt6_s997_a11a_vieta_relations_and_a2d_pure_columns_matches_derived
assert_no_sorry tpe_gpt6_s1001_a3a_six_and_seven_step_and_scale_decay_matches_derived
assert_pure_kernel tpe_gpt6_s1001_a3a_six_and_seven_step_and_scale_decay_matches_derived
assert_no_sorry tpe_gpt6_s1001_a11a_discriminant_and_a2d_pure_rows_matches_derived
assert_pure_kernel tpe_gpt6_s1001_a11a_discriminant_and_a2d_pure_rows_matches_derived
assert_no_sorry tpe_gpt6_s1005_a3a_eight_and_nine_step_and_alpha7_bracket_matches_derived
assert_pure_kernel tpe_gpt6_s1005_a3a_eight_and_nine_step_and_alpha7_bracket_matches_derived
assert_no_sorry tpe_gpt6_s1005_a11a_sum_of_squares_and_a2d_equal_first_two_matches_derived
assert_pure_kernel tpe_gpt6_s1005_a11a_sum_of_squares_and_a2d_equal_first_two_matches_derived
assert_no_sorry tpe_gpt6_s1009_a3a_ten_step_matches_derived
assert_pure_kernel tpe_gpt6_s1009_a3a_ten_step_matches_derived
assert_no_sorry tpe_gpt6_s1009_a11a_inv_a2d_matches_derived
assert_pure_kernel tpe_gpt6_s1009_a11a_inv_a2d_matches_derived

end PhysProof.TheoPhysEvalGPT6
