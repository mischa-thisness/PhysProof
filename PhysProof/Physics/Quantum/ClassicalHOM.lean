import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! Classical HOM visibility with explicit phase assumptions — For integrated input energies X,Y and squared mode overlap q in [0,1]. -/

set_option linter.style.longLine false

namespace PhysProof.Quantum.ClassicalHOM

open scoped BigOperators

structure Pulse where
  x : ℝ
  y : ℝ
  q : ℝ
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  q_nonneg : 0 ≤ q
  q_le_one : q ≤ 1

noncomputable def Pulse.center (p : Pulse) : ℝ := (p.x + p.y) / 2

noncomputable def Pulse.mixing (p : Pulse) : ℝ := p.x * p.y * p.q

noncomputable def Pulse.plus (p : Pulse) (φ : ℝ) : ℝ :=
  p.center + Real.sqrt p.mixing * Real.cos φ

noncomputable def Pulse.minus (p : Pulse) (φ : ℝ) : ℝ :=
  p.center - Real.sqrt p.mixing * Real.cos φ

theorem Pulse.mixing_nonneg (p : Pulse) : 0 ≤ p.mixing :=
  mul_nonneg (mul_nonneg p.x_nonneg p.y_nonneg) p.q_nonneg

theorem Pulse.center_nonneg (p : Pulse) : 0 ≤ p.center :=
  div_nonneg (add_nonneg p.x_nonneg p.y_nonneg) (by norm_num)

theorem Pulse.deficit_identity (p : Pulse) :
    4 * (p.center ^ 2 - p.mixing) =
      (p.x - p.y) ^ 2 + 4 * p.x * p.y * (1 - p.q) := by
  dsimp [Pulse.center, Pulse.mixing]
  ring

theorem Pulse.mixing_le_center_sq (p : Pulse) : p.mixing ≤ p.center ^ 2 := by
  have h := mul_nonneg (mul_nonneg p.x_nonneg p.y_nonneg) (sub_nonneg.mpr p.q_le_one)
  nlinarith [p.deficit_identity, sq_nonneg (p.x - p.y)]

theorem Pulse.outputs_nonneg (p : Pulse) (φ : ℝ) :
    0 ≤ p.plus φ ∧ 0 ≤ p.minus φ := by
  have hc := p.center_nonneg
  have hs := Real.sq_sqrt p.mixing_nonneg
  have hs0 := Real.sqrt_nonneg p.mixing
  have hsc : Real.sqrt p.mixing ≤ p.center := by
    nlinarith [p.mixing_le_center_sq]
  have hu := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hs0
  have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hs0
  dsimp [Pulse.plus, Pulse.minus]
  constructor <;> nlinarith

theorem Pulse.outputs_sum (p : Pulse) (φ : ℝ) :
    p.plus φ + p.minus φ = p.x + p.y := by
  dsimp [Pulse.plus, Pulse.minus, Pulse.center]
  ring

theorem Pulse.outputs_product (p : Pulse) (φ : ℝ) :
    p.plus φ * p.minus φ = p.center ^ 2 - p.mixing * Real.cos φ ^ 2 := by
  have hs := Real.sq_sqrt p.mixing_nonneg
  dsimp [Pulse.plus, Pulse.minus]
  nlinarith [sq_nonneg (Real.sqrt p.mixing * Real.cos φ)]

theorem Pulse.zero_overlap_product (p : Pulse) (hq : p.q = 0) (φ : ℝ) :
    p.plus φ * p.minus φ = p.center ^ 2 := by
  rw [p.outputs_product]
  simp [Pulse.mixing, hq]

structure PhaseLaw (κ : Type*) [Fintype κ] where
  weight : κ → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  sum_weight : ∑ j, weight j = 1
  phase : κ → ℝ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def PhaseLaw.mean (μ : PhaseLaw κ) (f : ℝ → ℝ) : ℝ :=
  ∑ j, μ.weight j * f (μ.phase j)

def PhaseLaw.Randomized (μ : PhaseLaw κ) : Prop :=
  μ.mean Real.cos = 0 ∧ μ.mean (fun φ => Real.cos φ ^ 2) = 1 / 2

theorem PhaseLaw.mean_plus (μ : PhaseLaw κ) (p : Pulse)
    (h : μ.mean Real.cos = 0) : μ.mean p.plus = p.center := by
  calc
    μ.mean p.plus = (∑ j, μ.weight j) * p.center +
        Real.sqrt p.mixing * μ.mean Real.cos := by
      simp only [mean, Pulse.plus, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = p.center := by rw [μ.sum_weight, h]; ring

theorem PhaseLaw.mean_minus (μ : PhaseLaw κ) (p : Pulse)
    (h : μ.mean Real.cos = 0) : μ.mean p.minus = p.center := by
  calc
    μ.mean p.minus = (∑ j, μ.weight j) * p.center -
        Real.sqrt p.mixing * μ.mean Real.cos := by
      simp only [mean, Pulse.minus, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = p.center := by rw [μ.sum_weight, h]; ring

theorem PhaseLaw.mean_product (μ : PhaseLaw κ) (p : Pulse) :
    μ.mean (fun φ => p.plus φ * p.minus φ) =
      p.center ^ 2 - p.mixing * μ.mean (fun φ => Real.cos φ ^ 2) := by
  calc
    μ.mean (fun φ => p.plus φ * p.minus φ) =
        (∑ j, μ.weight j) * p.center ^ 2 -
          p.mixing * μ.mean (fun φ => Real.cos φ ^ 2) := by
      simp only [mean, p.outputs_product, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [μ.sum_weight]; ring

structure Mixture (ι κ : Type*) [Fintype ι] [Fintype κ] where
  weight : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  sum_weight : ∑ i, weight i = 1
  pulse : ι → Pulse
  phaseLaw : ι → PhaseLaw κ

noncomputable def Mixture.baseline (m : Mixture ι κ) : ℝ :=
  ∑ i, m.weight i * (m.pulse i).center ^ 2

noncomputable def Mixture.coincidence (m : Mixture ι κ) : ℝ :=
  ∑ i, m.weight i * (m.phaseLaw i).mean
    (fun φ => (m.pulse i).plus φ * (m.pulse i).minus φ)

noncomputable def Mixture.overlapEnergy (m : Mixture ι κ) : ℝ :=
  ∑ i, m.weight i * (m.pulse i).mixing

noncomputable def Mixture.visibility (m : Mixture ι κ) : ℝ :=
  (m.baseline - m.coincidence) / m.baseline

def Mixture.Randomized (m : Mixture ι κ) : Prop :=
  ∀ i, (m.phaseLaw i).Randomized

theorem Mixture.coincidence_eq (m : Mixture ι κ) (h : m.Randomized) :
    m.coincidence = m.baseline - m.overlapEnergy / 2 := by
  unfold coincidence baseline overlapEnergy
  simp only [PhaseLaw.mean_product, (h _).2, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Mixture.overlapEnergy_bounds (m : Mixture ι κ) :
    0 ≤ m.overlapEnergy ∧ m.overlapEnergy ≤ m.baseline := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (m.weight_nonneg i) (m.pulse i).mixing_nonneg
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (m.pulse i).mixing_le_center_sq (m.weight_nonneg i)

theorem Mixture.coincidence_bounds (m : Mixture ι κ) (h : m.Randomized) :
    m.baseline / 2 ≤ m.coincidence ∧ m.coincidence ≤ m.baseline := by
  rw [m.coincidence_eq h]
  have hb := m.overlapEnergy_bounds
  constructor <;> linarith [hb.1, hb.2]

theorem Mixture.visibility_eq (m : Mixture ι κ) (h : m.Randomized) :
    m.visibility = m.overlapEnergy / (2 * m.baseline) := by
  rw [visibility, m.coincidence_eq h]
  ring

theorem Mixture.visibility_bounds (m : Mixture ι κ) (h : m.Randomized)
    (hD : 0 < m.baseline) : 0 ≤ m.visibility ∧ m.visibility ≤ 1 / 2 := by
  rw [m.visibility_eq h]
  have hb := m.overlapEnergy_bounds
  constructor
  · exact div_nonneg hb.1 (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2 * m.baseline)).2
    linarith [hb.2]

theorem Mixture.mean_outputs (m : Mixture ι κ)
    (h : ∀ i, (m.phaseLaw i).mean Real.cos = 0) :
    (∑ i, m.weight i * (m.phaseLaw i).mean (m.pulse i).plus) =
      (∑ i, m.weight i * (m.pulse i).center) ∧
    (∑ i, m.weight i * (m.phaseLaw i).mean (m.pulse i).minus) =
      (∑ i, m.weight i * (m.pulse i).center) := by
  constructor <;> apply Finset.sum_congr rfl <;> intro i _
  · rw [(m.phaseLaw i).mean_plus (m.pulse i) (h i)]
  · rw [(m.phaseLaw i).mean_minus (m.pulse i) (h i)]

def Pulse.withoutOverlap (p : Pulse) : Pulse :=
  { p with q := 0, q_nonneg := le_refl 0, q_le_one := by norm_num }

def Mixture.reference (m : Mixture ι κ) : Mixture ι κ :=
  { m with pulse := fun i => (m.pulse i).withoutOverlap }

theorem Mixture.reference_coincidence (m : Mixture ι κ) :
    m.reference.coincidence = m.baseline := by
  unfold coincidence baseline reference
  simp only [PhaseLaw.mean_product]
  simp [Pulse.withoutOverlap, Pulse.mixing, Pulse.center]

theorem Mixture.reference_mean_outputs (m : Mixture ι κ) :
    (∑ i, m.reference.weight i * (m.reference.phaseLaw i).mean
      (m.reference.pulse i).plus) = (∑ i, m.weight i * (m.pulse i).center) ∧
    (∑ i, m.reference.weight i * (m.reference.phaseLaw i).mean
      (m.reference.pulse i).minus) = (∑ i, m.weight i * (m.pulse i).center) := by
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp [reference, Pulse.withoutOverlap, PhaseLaw.mean, Pulse.plus, Pulse.minus,
      Pulse.mixing, Pulse.center, ← Finset.sum_mul, (m.phaseLaw i).sum_weight]

theorem Mixture.normalized_visibility (m : Mixture ι κ) (hD : m.baseline ≠ 0)
    (N : ℝ) (hN : N ≠ 0) :
    (m.baseline / N - m.coincidence / N) / (m.baseline / N) = m.visibility := by
  unfold visibility
  field_simp

theorem Mixture.mean_center_pos (m : Mixture ι κ) (hD : 0 < m.baseline) :
    0 < ∑ i, m.weight i * (m.pulse i).center := by
  have hn i (_ : i ∈ Finset.univ) : 0 ≤ m.weight i * (m.pulse i).center ^ 2 :=
    mul_nonneg (m.weight_nonneg i) (sq_nonneg _)
  obtain ⟨i, hi, hp⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp hD
  have hiw : 0 < m.weight i := by
    rcases mul_pos_iff.mp hp with h | h
    · exact h.1
    · linarith [m.weight_nonneg i]
  have hic : 0 < (m.pulse i).center := by
    rcases mul_pos_iff.mp hp with h | h
    · nlinarith [(m.pulse i).center_nonneg]
    · linarith [m.weight_nonneg i]
  apply (Finset.sum_pos_iff_of_nonneg
    (fun j _ => mul_nonneg (m.weight_nonneg j) (m.pulse j).center_nonneg)).2
  exact ⟨i, hi, mul_pos hiw hic⟩

theorem Mixture.normalized_visibility_of_positive_baseline (m : Mixture ι κ)
    (hD : 0 < m.baseline) :
    let N := (∑ i, m.weight i * (m.pulse i).center) ^ 2
    0 < N ∧ (m.baseline / N - m.coincidence / N) / (m.baseline / N) =
      m.visibility := by
  have hp := sq_pos_of_pos (m.mean_center_pos hD)
  exact ⟨hp, m.normalized_visibility (ne_of_gt hD) _ (ne_of_gt hp)⟩

noncomputable def Mixture.singlesProduct (m : Mixture ι κ) : ℝ :=
  (∑ i, m.weight i * (m.phaseLaw i).mean (m.pulse i).plus) *
    (∑ i, m.weight i * (m.phaseLaw i).mean (m.pulse i).minus)

theorem Mixture.singlesProduct_eq (m : Mixture ι κ)
    (h : ∀ i, (m.phaseLaw i).mean Real.cos = 0) :
    m.singlesProduct = (∑ i, m.weight i * (m.pulse i).center) ^ 2 ∧
    m.reference.singlesProduct = (∑ i, m.weight i * (m.pulse i).center) ^ 2 := by
  have hm := m.mean_outputs h
  have hr := m.reference_mean_outputs
  unfold singlesProduct
  rw [hm.1, hm.2, hr.1, hr.2]
  constructor <;> ring

theorem Mixture.correlation_visibility_eq (m : Mixture ι κ)
    (h : ∀ i, (m.phaseLaw i).mean Real.cos = 0) (hD : 0 < m.baseline) :
    0 < m.singlesProduct ∧ 0 < m.reference.singlesProduct ∧
    ((m.reference.coincidence / m.reference.singlesProduct) -
      (m.coincidence / m.singlesProduct)) /
      (m.reference.coincidence / m.reference.singlesProduct) = m.visibility := by
  have hn := m.singlesProduct_eq h
  have hp := m.normalized_visibility_of_positive_baseline hD
  rw [hn.1, hn.2, m.reference_coincidence]
  exact ⟨hp.1, hp.1, hp.2⟩

def unitPulse : Pulse := ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

noncomputable def fourPhases : PhaseLaw (Fin 4) where
  weight := fun _ => 1 / 4
  weight_nonneg := by intro _; norm_num
  sum_weight := by norm_num [Fin.sum_univ_succ]
  phase := ![0, Real.pi / 2, Real.pi, Real.pi / 2 + Real.pi]

theorem fourPhases_randomized : fourPhases.Randomized := by
  norm_num [PhaseLaw.Randomized, PhaseLaw.mean, fourPhases, Fin.sum_univ_succ,
    Real.cos_add_pi]

def singlePulse (p : Pulse) (μ : PhaseLaw κ) : Mixture (Fin 1) κ where
  weight := fun _ => 1
  weight_nonneg := by intro _; norm_num
  sum_weight := by simp
  pulse := fun _ => p
  phaseLaw := fun _ => μ

theorem fourPhases_attains_half :
    (singlePulse unitPulse fourPhases).Randomized ∧
    (singlePulse unitPulse fourPhases).baseline = 1 ∧
    (singlePulse unitPulse fourPhases).visibility = 1 / 2 := by
  have hr : (singlePulse unitPulse fourPhases).Randomized := fun _ => fourPhases_randomized
  refine ⟨hr, ?_, ?_⟩
  · norm_num [Mixture.baseline, singlePulse, unitPulse, Pulse.center]
  · rw [Mixture.visibility_eq _ hr]
    norm_num [Mixture.overlapEnergy, Mixture.baseline, singlePulse, unitPulse,
      Pulse.mixing, Pulse.center]

noncomputable def oppositePhases : PhaseLaw (Fin 2) where
  weight := fun _ => 1 / 2
  weight_nonneg := by intro _; norm_num
  sum_weight := by norm_num [Fin.sum_univ_two]
  phase := ![0, Real.pi]

theorem oppositePhases_moments : oppositePhases.mean Real.cos = 0 ∧
    oppositePhases.mean (fun φ => Real.cos φ ^ 2) = 1 := by
  norm_num [PhaseLaw.mean, oppositePhases, Fin.sum_univ_two]

theorem first_moment_alone_counterexample :
    oppositePhases.mean Real.cos = 0 ∧
    ¬ oppositePhases.Randomized ∧
    (singlePulse unitPulse oppositePhases).baseline = 1 ∧
    (singlePulse unitPulse oppositePhases).visibility = 1 := by
  refine ⟨oppositePhases_moments.1, ?_, ?_, ?_⟩
  · intro h
    linarith [h.2, oppositePhases_moments.2]
  · norm_num [Mixture.baseline, singlePulse, unitPulse, Pulse.center]
  · norm_num [Mixture.visibility, Mixture.baseline, Mixture.coincidence,
      singlePulse, PhaseLaw.mean_product, oppositePhases_moments.2,
      unitPulse, Pulse.center, Pulse.mixing]

noncomputable def quadraturePhases : PhaseLaw (Fin 2) where
  weight := fun _ => 1 / 2
  weight_nonneg := by intro _; norm_num
  sum_weight := by norm_num [Fin.sum_univ_two]
  phase := ![Real.pi / 2, Real.pi / 2 + Real.pi]

theorem quadraturePhases_moments : quadraturePhases.mean Real.cos = 0 ∧
    quadraturePhases.mean (fun φ => Real.cos φ ^ 2) = 0 := by
  norm_num [PhaseLaw.mean, quadraturePhases, Fin.sum_univ_two, Real.cos_add_pi]

noncomputable def energyPhaseCorrelated : Mixture (Fin 2) (Fin 2) where
  weight := fun _ => 1 / 2
  weight_nonneg := by intro _; norm_num
  sum_weight := by norm_num [Fin.sum_univ_two]
  pulse := ![unitPulse, ⟨1 / 2, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩]
  phaseLaw := ![oppositePhases, quadraturePhases]

theorem marginal_randomization_counterexample :
    (∑ i, energyPhaseCorrelated.weight i *
      (energyPhaseCorrelated.phaseLaw i).mean Real.cos) = 0 ∧
    (∑ i, energyPhaseCorrelated.weight i *
      (energyPhaseCorrelated.phaseLaw i).mean (fun φ => Real.cos φ ^ 2)) = 1 / 2 ∧
    energyPhaseCorrelated.baseline = 5 / 8 ∧
    energyPhaseCorrelated.coincidence = 1 / 8 ∧
    energyPhaseCorrelated.visibility = 4 / 5 := by
  norm_num [Mixture.visibility, Mixture.baseline, Mixture.coincidence,
    energyPhaseCorrelated, Fin.sum_univ_two, PhaseLaw.mean_product,
    oppositePhases_moments.1, oppositePhases_moments.2,
    quadraturePhases_moments.1, quadraturePhases_moments.2,
    unitPulse, Pulse.center, Pulse.mixing]

example : (singlePulse
    ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩ fourPhases).baseline = 0 := by
  norm_num [Mixture.baseline, singlePulse, Pulse.center]

end PhysProof.Quantum.ClassicalHOM

assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Pulse.outputs_nonneg
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Pulse.outputs_product
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.visibility_bounds
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.mean_outputs
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.reference_coincidence
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.reference_mean_outputs
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.normalized_visibility
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.mean_center_pos
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.Mixture.correlation_visibility_eq
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.fourPhases_attains_half
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.first_moment_alone_counterexample
assert_pure_kernel PhysProof.Quantum.ClassicalHOM.marginal_randomization_counterexample
