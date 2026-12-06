import PhysProof.Physics.QFT.Constructive.PlaquetteExpectation
import Mathlib.MeasureTheory.Group.Integral

/-! The Haar-point plaquette expectation vanishes (center trick) — road-003 U5 — the U4 statement finding upgraded to theorem grade. -/

namespace PhysProof
namespace WilsonGibbs

open MeasureTheory WilsonConfiguration Matrix

section Generic

variable {X : Type*} [MeasurableSpace X]

theorem gibbsMeasure_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) : gibbsMeasure μ S 0 = μ := by
  have hden : (fun x => ENNReal.ofReal (Real.exp (-0 * S x)))
      = (1 : X → ENNReal) := by
    funext x; simp
  have hz : partitionZ μ S 0 = 1 := by
    unfold partitionZ
    simp [integral_const, probReal_univ]
  unfold gibbsMeasure
  rw [hden, hz, withDensity_one]
  simp

end Generic

section Wilson

variable {N : ℕ} {E : Type*} [Fintype E]

theorem wilsonGibbs_zero (P : Finset (Fin 4 → E × Bool)) :
    wilsonGibbs (N := N) (E := E) P 0 = configMeasure N E :=
  gibbsMeasure_zero _ _

noncomputable def negOneSU2 : GaugeGroup 2 :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff', star_neg, star_one, neg_mul_neg,
        one_mul]
    · simp [Matrix.det_neg]⟩

@[simp] theorem coe_negOneSU2 :
    ((negOneSU2 : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl

noncomputable def centerFlip [DecidableEq E] (e₀ : E) : ConfigSpace 2 E :=
  Function.update (1 : ConfigSpace 2 E) e₀ negOneSU2

theorem plaqObservable_centerFlip_mul [DecidableEq E] (e₀ : E)
    (p : Fin 4 → E × Bool) (hp0 : p 0 = (e₀, true))
    (h1 : (p 1).1 ≠ e₀) (h2 : (p 2).1 ≠ e₀) (h3 : (p 3).1 ≠ e₀)
    (U : ConfigSpace 2 E) :
    plaqObservable p (centerFlip e₀ * U) = -plaqObservable p U := by
  have hedge0 : edgeFactor (centerFlip e₀ * U) (p 0)
      = negOneSU2 * edgeFactor U (p 0) := by
    rw [hp0]
    unfold edgeFactor
    simp [centerFlip, Function.update_apply]
  have hedge : ∀ i : Fin 4, (p i).1 ≠ e₀ →
      edgeFactor (centerFlip e₀ * U) (p i) = edgeFactor U (p i) := by
    intro i hi
    have happ : (centerFlip e₀ * U) (p i).1 = U (p i).1 := by
      simp [centerFlip, Function.update_apply, hi]
    unfold edgeFactor
    rw [happ]
  have hhol : plaqHolonomy (centerFlip e₀ * U) p
      = negOneSU2 * plaqHolonomy U p := by
    unfold plaqHolonomy
    rw [hedge0, hedge 1 h1, hedge 2 h2, hedge 3 h3]
    group
  unfold plaqObservable
  rw [hhol]
  have hcoe : ((negOneSU2 * plaqHolonomy U p : GaugeGroup 2)
      : Matrix (Fin 2) (Fin 2) ℂ)
      = -((plaqHolonomy U p : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [neg_one_mul]
  rw [hcoe, Matrix.trace_neg, Complex.neg_re, mul_neg]

theorem plaqExpectation_haar_zero [DecidableEq E]
    (P : Finset (Fin 4 → E × Bool)) (e₀ : E) (p : Fin 4 → E × Bool)
    (hp0 : p 0 = (e₀, true)) (h1 : (p 1).1 ≠ e₀) (h2 : (p 2).1 ≠ e₀)
    (h3 : (p 3).1 ≠ e₀) :
    plaqExpectation (N := 2) (E := E) P 0 p = 0 := by
  unfold plaqExpectation
  rw [wilsonGibbs_zero]
  exact integral_eq_zero_of_mul_left_eq_neg (g := centerFlip e₀)
    (fun U => plaqObservable_centerFlip_mul e₀ p hp0 h1 h2 h3 U)

theorem su2_haar_point_anchor :
    plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} 0
      anchorPlaquette = 0 :=
  plaqExpectation_haar_zero {anchorPlaquette} 0 anchorPlaquette rfl
    (by decide) (by decide) (by decide)

theorem haar_point_refutes_positivity :
    ¬ (0 < plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} 0
      anchorPlaquette) := by
  rw [su2_haar_point_anchor]
  exact lt_irrefl 0

end Wilson

end WilsonGibbs
end PhysProof

namespace PhysProof.WilsonGibbs
assert_no_sorry gibbsMeasure_zero
assert_no_sorry plaqObservable_centerFlip_mul
assert_no_sorry plaqExpectation_haar_zero
assert_no_sorry su2_haar_point_anchor
assert_no_sorry haar_point_refutes_positivity
end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_pure_kernel gibbsMeasure_zero
assert_pure_kernel plaqObservable_centerFlip_mul
assert_pure_kernel plaqExpectation_haar_zero
assert_pure_kernel su2_haar_point_anchor
assert_pure_kernel haar_point_refutes_positivity
end PhysProof.WilsonGibbs
