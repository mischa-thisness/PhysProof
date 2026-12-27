import PhysProof.Linter
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Gravity.CovariantEntropyBoundExamples
import PhysProof.Util.AssertPureKernel

/-! Covariant Entropy Bound from the Null Jacobi Equation — D'' = -R D and Einstein's equation give Raychaudhuri's equation in four dimensions. With the FMW flux condition, still an assumption, this gives the classical bound. -/

open MeasureTheory Set Filter Topology Matrix

namespace PhysProof.Physics.Gravity.CovariantEntropyBound

structure IsNullJacobiGenerator (GN Λ : ℝ) (D V tidal : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (energyFlux entropyFlux : ℝ → ℝ) : Prop where
  newton_pos : 0 < GN
  length_pos : 0 < Λ
  deviation_zero : D 0 = 1
  surface_orthogonal : (V 0).IsSymm
  initial_expansion_nonpos : (V 0).trace ≤ 0
  deviation_continuousOn : ∀ i j, ContinuousOn (fun t => D t i j) (Icc 0 Λ)
  velocity_continuousOn : ∀ i j, ContinuousOn (fun t => V t i j) (Ico 0 Λ)
  deviation_deriv : ∀ t ∈ Ioo 0 Λ, ∀ i j, HasDerivAt (fun x => D x i j) (V t i j) t
  jacobi : ∀ t ∈ Ioo 0 Λ, ∀ i j, HasDerivAt (fun x => V x i j) (-(tidal t * D t) i j) t
  tidal_symm : ∀ t ∈ Ioo 0 Λ, (tidal t).IsSymm
  einstein : ∀ t ∈ Ioo 0 Λ, (tidal t).trace = 8 * Real.pi * GN * energyFlux t
  before_caustic : ∀ t ∈ Ico 0 Λ, 0 < (D t).det
  entropyFlux_measurable : AEStronglyMeasurable entropyFlux (volume.restrict (Ioc 0 Λ))
  entropyFlux_le : ∀ t ∈ Ioo 0 Λ, |entropyFlux t| ≤ Real.pi * (Λ - t) * energyFlux t

def opticalNumerator (D V : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  V * D.adjugate

noncomputable def jacobiExpansion (D V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (opticalNumerator D V).trace / D.det

noncomputable def jacobiShearSq (D V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((opticalNumerator D V 0 0 - opticalNumerator D V 1 1) ^ 2 / 2 +
    2 * opticalNumerator D V 0 1 * opticalNumerator D V 1 0) / D.det ^ 2

theorem trace_opticalNumerator (D V : Matrix (Fin 2) (Fin 2) ℝ) :
    (opticalNumerator D V).trace =
      V 0 0 * D 1 1 - V 0 1 * D 1 0 + (V 1 1 * D 0 0 - V 1 0 * D 0 1) := by
  simp only [opticalNumerator, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  ring

namespace IsNullJacobiGenerator

variable {GN Λ : ℝ} {D V R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T s : ℝ → ℝ}

theorem vorticity_eq_zero (h : IsNullJacobiGenerator GN Λ D V R T s) {t : ℝ}
    (ht : t ∈ Ico 0 Λ) :
    D t 0 0 * V t 0 1 + D t 1 0 * V t 1 1 - D t 0 1 * V t 0 0 - D t 1 1 * V t 1 0 = 0 := by
  have hD : ∀ i j, ContinuousOn (fun t => D t i j) (Ico 0 Λ) := fun i j =>
    (h.deviation_continuousOn i j).mono Ico_subset_Icc_self
  have hV := h.velocity_continuousOn
  have hcont : ContinuousOn (fun t => D t 0 0 * V t 0 1 + D t 1 0 * V t 1 1 -
      D t 0 1 * V t 0 0 - D t 1 1 * V t 1 0) (Ico 0 Λ) :=
    ((((hD 0 0).mul (hV 0 1)).add ((hD 1 0).mul (hV 1 1))).sub ((hD 0 1).mul (hV 0 0))).sub
      ((hD 1 1).mul (hV 1 0))
  have hder : ∀ x ∈ Ioo 0 Λ, HasDerivAt (fun t => D t 0 0 * V t 0 1 + D t 1 0 * V t 1 1 -
      D t 0 1 * V t 0 0 - D t 1 1 * V t 1 0) 0 x := by
    intro x hx
    have hd := h.deviation_deriv x hx
    have hj := h.jacobi x hx
    have hs : R x 1 0 = R x 0 1 := (h.tidal_symm x hx).apply 0 1
    refine (((((hd 0 0).mul (hj 0 1)).add ((hd 1 0).mul (hj 1 1))).sub
      ((hd 0 1).mul (hj 0 0))).sub ((hd 1 1).mul (hj 1 0))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hs]
    ring
  have h0 : ∀ x ∈ interior (Ico 0 Λ), HasDerivWithinAt (fun t => D t 0 0 * V t 0 1 +
      D t 1 0 * V t 1 1 - D t 0 1 * V t 0 0 - D t 1 1 * V t 1 0) ((fun _ => (0 : ℝ)) x)
      (interior (Ico 0 Λ)) x := by
    intro x hx
    rw [interior_Ico] at hx ⊢
    exact (hder x hx).hasDerivWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Λ) hcont h0
    fun _ _ => le_rfl
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 Λ) hcont h0
    fun _ _ => le_rfl
  have hz : (0 : ℝ) ∈ Ico 0 Λ := left_mem_Ico.2 h.length_pos
  have h1 := hanti hz ht ht.1
  have h2 := hmono hz ht ht.1
  have hs : V 0 1 0 = V 0 0 1 := h.surface_orthogonal.apply 0 1
  simp only [h.deviation_zero, Matrix.one_apply_eq, hs,
    Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0)] at h1 h2
  linarith

theorem shearSq_nonneg (h : IsNullJacobiGenerator GN Λ D V R T s) {t : ℝ} (ht : t ∈ Ico 0 Λ) :
    0 ≤ jacobiShearSq (D t) (V t) := by
  have hw := h.vorticity_eq_zero ht
  have hsymm : opticalNumerator (D t) (V t) 1 0 = opticalNumerator (D t) (V t) 0 1 := by
    simp only [opticalNumerator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
    linarith
  rw [jacobiShearSq, hsymm]
  refine div_nonneg ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (opticalNumerator (D t) (V t) 0 0 - opticalNumerator (D t) (V t) 1 1),
    sq_nonneg (opticalNumerator (D t) (V t) 0 1)]

theorem hasDerivAt_det (h : IsNullJacobiGenerator GN Λ D V R T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => (D x).det) (opticalNumerator (D t) (V t)).trace t := by
  have hd := h.deviation_deriv t ht
  simp only [Matrix.det_fin_two]
  refine (((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0))).congr_deriv ?_
  rw [trace_opticalNumerator]
  ring

theorem hasDerivAt_trace (h : IsNullJacobiGenerator GN Λ D V R T s) {t : ℝ}
    (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => (opticalNumerator (D x) (V x)).trace)
      (2 * (V t).det - (R t).trace * (D t).det) t := by
  have hd := h.deviation_deriv t ht
  have hj := h.jacobi t ht
  simp only [trace_opticalNumerator]
  refine ((((hj 0 0).mul (hd 1 1)).sub ((hj 0 1).mul (hd 1 0))).add
    (((hj 1 1).mul (hd 0 0)).sub ((hj 1 0).mul (hd 0 1)))).congr_deriv ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem raychaudhuri (h : IsNullJacobiGenerator GN Λ D V R T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => jacobiExpansion (D x) (V x))
      (-(jacobiExpansion (D t) (V t)) ^ 2 / 2 - jacobiShearSq (D t) (V t) -
        8 * Real.pi * GN * T t) t := by
  have hdet := (h.before_caustic t ⟨ht.1.le, ht.2⟩).ne'
  refine ((h.hasDerivAt_trace ht).div (h.hasDerivAt_det ht) hdet).congr_deriv ?_
  have hkey : (opticalNumerator (D t) (V t)).trace ^ 2 / 2 -
      ((opticalNumerator (D t) (V t) 0 0 - opticalNumerator (D t) (V t) 1 1) ^ 2 / 2 +
        2 * opticalNumerator (D t) (V t) 0 1 * opticalNumerator (D t) (V t) 1 0) =
      2 * (V t).det * (D t).det := by
    simp only [opticalNumerator, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one]
    ring
  rw [← h.einstein t ht, jacobiExpansion, jacobiShearSq]
  generalize (D t).det = d at *
  generalize (V t).det = v at *
  generalize (R t).trace = r at *
  generalize (opticalNumerator (D t) (V t)).trace = e at *
  generalize (opticalNumerator (D t) (V t) 0 0 - opticalNumerator (D t) (V t) 1 1) ^ 2 / 2 +
        2 * opticalNumerator (D t) (V t) 0 1 * opticalNumerator (D t) (V t) 1 0 = q at *
  have hq : q = e ^ 2 / 2 - 2 * v * d := by linarith
  rw [hq]
  field_simp
  ring

theorem isFMWGenerator (h : IsNullJacobiGenerator GN Λ D V R T s) :
    IsFMWGenerator GN Λ (fun t => (D t).det) (fun t => jacobiExpansion (D t) (V t))
      (fun t => jacobiShearSq (D t) (V t)) T s := by
  have hD := h.deviation_continuousOn
  have hD' : ∀ i j, ContinuousOn (fun t => D t i j) (Ico 0 Λ) := fun i j =>
    (hD i j).mono Ico_subset_Icc_self
  have hV := h.velocity_continuousOn
  have hdetc : ContinuousOn (fun t => (D t).det) (Icc 0 Λ) := by
    simp only [Matrix.det_fin_two]
    exact ((hD 0 0).mul (hD 1 1)).sub ((hD 0 1).mul (hD 1 0))
  refine
    { newton_pos := h.newton_pos
      length_pos := h.length_pos
      area_zero := by simp only [h.deviation_zero, Matrix.det_one]
      area_pos := h.before_caustic
      area_continuousOn := hdetc
      expansion_continuousOn := ?_
      area_deriv := ?_
      raychaudhuri := fun t ht => h.raychaudhuri ht
      shearSq_nonneg := fun t ht => h.shearSq_nonneg ⟨ht.1.le, ht.2⟩
      expansion_zero_nonpos := ?_
      entropyFlux_measurable := h.entropyFlux_measurable
      entropyFlux_le := h.entropyFlux_le }
  · have hnum : ContinuousOn (fun t => (opticalNumerator (D t) (V t)).trace) (Ico 0 Λ) := by
      simp only [trace_opticalNumerator]
      exact (((hV 0 0).mul (hD' 1 1)).sub ((hV 0 1).mul (hD' 1 0))).add
        (((hV 1 1).mul (hD' 0 0)).sub ((hV 1 0).mul (hD' 0 1)))
    exact hnum.div (hdetc.mono Ico_subset_Icc_self) fun t ht => (h.before_caustic t ht).ne'
  · intro t ht
    have hdet := (h.before_caustic t ⟨ht.1.le, ht.2⟩).ne'
    refine (h.hasDerivAt_det ht).congr_deriv ?_
    exact (div_mul_cancel₀ _ hdet).symm
  · have h1 := h.initial_expansion_nonpos
    simp only [jacobiExpansion, opticalNumerator, h.deviation_zero, Matrix.adjugate_one, mul_one,
      Matrix.det_one, div_one]
    exact h1

end IsNullJacobiGenerator

theorem classical_covariant_entropy_bound_per_generator_of_null_jacobi_equation_and_FMW_flux_condition
    {GN Λ : ℝ} {D V R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {T s : ℝ → ℝ}
    (h : IsNullJacobiGenerator GN Λ D V R T s) :
    IntervalIntegrable (fun t => s t * (D t).det) volume 0 Λ ∧
      ∫ t in 0..Λ, s t * (D t).det ≤ (1 - (D Λ).det) / (4 * GN) ∧
      (1 - (D Λ).det) / (4 * GN) ≤ 1 / (4 * GN) :=
  classical_covariant_entropy_bound_per_generator_of_FMW_flux_condition h.isFMWGenerator

theorem uniform_null_jacobi_generator {GN T₀ Λ ω : ℝ} (hG : 0 < GN) (hΛ : 0 < Λ)
    (hω : 0 < ω) (hfocus : ω ^ 2 = 4 * Real.pi * GN * T₀) (hΛω : ω * Λ ≤ Real.pi / 2) :
    IsNullJacobiGenerator GN Λ (fun t => Real.cos (ω * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun t => (-Real.sin (ω * t) * ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => ω ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => T₀)
      (fun t => Real.pi * (Λ - t) * T₀) := by
  have hF := uniform_energy_generator hG hΛ hω hfocus hΛω
  have hlin : ∀ t : ℝ, HasDerivAt (fun x => ω * x) ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul ω
  refine
    { newton_pos := hG
      length_pos := hΛ
      deviation_zero := by simp
      surface_orthogonal := by simp [Matrix.IsSymm]
      initial_expansion_nonpos := by simp
      deviation_continuousOn := fun i j => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        fun_prop
      velocity_continuousOn := fun i j => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        fun_prop
      deviation_deriv := ?_
      jacobi := ?_
      tidal_symm := fun _ _ => by simp [Matrix.IsSymm]
      einstein := ?_
      before_caustic := ?_
      entropyFlux_measurable := hF.entropyFlux_measurable
      entropyFlux_le := hF.entropyFlux_le }
  · intro t _ i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact ((Real.hasDerivAt_cos (ω * t)).comp t (hlin t)).mul_const _
  · intro t _ i j
    simp only [Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, one_mul]
    refine ((((Real.hasDerivAt_sin (ω * t)).comp t (hlin t)).neg.mul_const ω).mul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).congr_deriv ?_
    ring
  · intro t _
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [hfocus]
    push_cast
    ring
  · intro t ht
    have h1 := hF.area_pos t ht
    simpa [Matrix.det_smul] using h1

end PhysProof.Physics.Gravity.CovariantEntropyBound

namespace PhysProof.Physics.Gravity.CovariantEntropyBound
assert_no_sorry IsNullJacobiGenerator.isFMWGenerator
assert_pure_kernel IsNullJacobiGenerator.isFMWGenerator
assert_no_sorry classical_covariant_entropy_bound_per_generator_of_null_jacobi_equation_and_FMW_flux_condition
assert_pure_kernel classical_covariant_entropy_bound_per_generator_of_null_jacobi_equation_and_FMW_flux_condition
assert_no_sorry uniform_null_jacobi_generator
assert_pure_kernel uniform_null_jacobi_generator
end PhysProof.Physics.Gravity.CovariantEntropyBound
