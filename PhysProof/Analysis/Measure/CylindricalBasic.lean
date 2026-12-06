import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Cylindrical measure definitions and nuclear-space interfaces — The definitions and elementary proofs formerly in `Cylindrical.lean` live here so that the product extension. -/

noncomputable section

open MeasureTheory Complex
open scoped BigOperators

namespace PhysProof

section Nuclear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def _root_.Seminorm.IsHilbertian (p : Seminorm ℝ E) : Prop :=
  ∀ x y : E, p (x + y) ^ 2 + p (x - y) ^ 2 = 2 * (p x ^ 2 + p y ^ 2)

def _root_.Seminorm.innerProd (p : Seminorm ℝ E) (x y : E) : ℝ :=
  (p (x + y) ^ 2 - p (x - y) ^ 2) / 4

def _root_.Seminorm.IsOrthonormalSeq (p : Seminorm ℝ E) {n : ℕ} (e : Fin n → E) : Prop :=
  ∀ i j, p.innerProd (e i) (e j) = if i = j then 1 else 0

def _root_.Seminorm.IsHilbertSchmidtEmbedding (p q : Seminorm ℝ E) : Prop :=
  q ≤ p ∧ ∃ C : ℝ, ∀ (n : ℕ) (e : Fin n → E), p.IsOrthonormalSeq e → ∑ i, q (e i) ^ 2 ≤ C

class IsHilbertNuclear (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    Prop where
  nuclear_hilbert_embeddings :
    ∃ p : ℕ → Seminorm ℝ E,
      (∀ n, (p n).IsHilbertian) ∧
      WithSeminorms (fun n => p n) ∧
      (∀ n, (p (n + 1)).IsHilbertSchmidtEmbedding (p n))

end Nuclear

section CylinderSigmaAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

instance WeakDual.cylinderMeasurableSpace : MeasurableSpace (WeakDual ℝ E) :=
  ⨆ f : E, MeasurableSpace.comap (fun ω : WeakDual ℝ E => ω f) inferInstance

theorem WeakDual.measurable_eval (f : E) :
    Measurable (fun ω : WeakDual ℝ E => ω f) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun g : E => MeasurableSpace.comap (fun ω : WeakDual ℝ E => ω g)
    (inferInstance : MeasurableSpace ℝ)) f

def WeakDual.evalAt {n : ℕ} (f : Fin n → E) : WeakDual ℝ E → (Fin n → ℝ) :=
  fun ω i => ω (f i)

theorem WeakDual.measurable_evalAt {n : ℕ} (f : Fin n → E) :
    Measurable (WeakDual.evalAt f) :=
  measurable_pi_iff.2 fun i => WeakDual.measurable_eval (f i)

end CylinderSigmaAlgebra

theorem measurable_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun v : Fin n → ℝ => M.mulVec v) := by
  have hcont : Continuous (fun v : Fin n → ℝ => M.mulVec v) := by
    have h := (Matrix.mulVecLin M).continuous_of_finiteDimensional
    have heq : (fun v : Fin n → ℝ => M.mulVec v) = ⇑(Matrix.mulVecLin M) := by
      funext v; simp
    rw [heq]; exact h
  exact hcont.measurable

@[ext]
structure CylindricalMeasure (E : Type*) [AddCommGroup E] [Module ℝ E] where
  marginal : ∀ (n : ℕ), (Fin n → E) → Measure (Fin n → ℝ)
  isProbabilityMeasure : ∀ (n : ℕ) (f : Fin n → E), IsProbabilityMeasure (marginal n f)
  consistent : ∀ {n m : ℕ} (f : Fin n → E) (M : Matrix (Fin m) (Fin n) ℝ),
    marginal m (fun j => ∑ i, M j i • f i) = (marginal n f).map (fun v => M.mulVec v)

namespace CylindricalMeasure

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

instance (μ : CylindricalMeasure E) (n : ℕ) (f : Fin n → E) :
    IsProbabilityMeasure (μ.marginal n f) :=
  μ.isProbabilityMeasure n f

def diracZero : CylindricalMeasure E where
  marginal _ _ := Measure.dirac 0
  isProbabilityMeasure _ _ := inferInstance
  consistent _ M := by
    rw [Measure.map_dirac' (measurable_mulVec M) 0, Matrix.mulVec_zero]

instance : Inhabited (CylindricalMeasure E) := ⟨diracZero⟩

def charFn (μ : CylindricalMeasure E) (f : E) : ℂ :=
  ∫ t : Fin 1 → ℝ, Complex.exp (Complex.I * (t 0 : ℂ)) ∂(μ.marginal 1 (fun _ => f))

theorem marginal_one_zero (μ : CylindricalMeasure E) :
    μ.marginal 1 (fun _ => (0 : E)) = Measure.dirac 0 := by
  have h := μ.consistent (m := 1) (fun i : Fin 0 => Fin.elim0 i)
    (0 : Matrix (Fin 1) (Fin 0) ℝ)
  have hz : (fun j : Fin 1 => ∑ i : Fin 0, (0 : Matrix (Fin 1) (Fin 0) ℝ) j i • Fin.elim0 i)
      = fun _ => (0 : E) := by
    funext j; simp
  have hmv : (fun v : Fin 0 → ℝ => (0 : Matrix (Fin 1) (Fin 0) ℝ).mulVec v)
      = fun _ => (0 : Fin 1 → ℝ) := by
    funext v; exact Matrix.zero_mulVec v
  rw [hz, hmv, Measure.map_const, measure_univ, one_smul] at h
  exact h

theorem charFn_zero (μ : CylindricalMeasure E) : μ.charFn 0 = 1 := by
  unfold charFn
  rw [marginal_one_zero, integral_dirac]
  simp

section OfMeasure

variable [TopologicalSpace E]

def ofMeasure (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν] :
    CylindricalMeasure E where
  marginal _ f := ν.map (WeakDual.evalAt f)
  isProbabilityMeasure _ _ := inferInstance
  consistent f M := by
    rw [Measure.map_map (measurable_mulVec M) (WeakDual.measurable_evalAt f)]
    congr 1
    funext ω j
    simp [WeakDual.evalAt, Function.comp, Matrix.mulVec, dotProduct, map_sum, map_smul,
      smul_eq_mul]

def charFunctional (ν : Measure (WeakDual ℝ E)) (f : E) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((ω f : ℝ) : ℂ)) ∂ν

theorem charFn_ofMeasure (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν] (f : E) :
    (ofMeasure ν).charFn f = charFunctional ν f := by
  unfold charFn charFunctional ofMeasure
  simp only
  rw [integral_map (WeakDual.measurable_evalAt _).aemeasurable]
  · rfl
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply (0 : Fin 1))))).aestronglyMeasurable

def Extends (ν : Measure (WeakDual ℝ E)) (μ : CylindricalMeasure E) : Prop :=
  ∀ (n : ℕ) (f : Fin n → E), ν.map (WeakDual.evalAt f) = μ.marginal n f

theorem extends_ofMeasure (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν] :
    Extends ν (ofMeasure ν) :=
  fun _ _ => rfl

theorem ofMeasure_eq_of_extends (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν]
    (μ : CylindricalMeasure E) (h : Extends ν μ) : ofMeasure ν = μ :=
  CylindricalMeasure.ext (funext fun n => funext fun f => h n f)

theorem charFn_eq_charFunctional_of_extends (ν : Measure (WeakDual ℝ E))
    [IsProbabilityMeasure ν] (μ : CylindricalMeasure E) (h : Extends ν μ) (f : E) :
    μ.charFn f = charFunctional ν f := by
  rw [← ofMeasure_eq_of_extends ν μ h, charFn_ofMeasure]

end OfMeasure

end CylindricalMeasure

end PhysProof

namespace PhysProof

assert_no_sorry CylindricalMeasure
assert_no_sorry CylindricalMeasure.diracZero
assert_no_sorry CylindricalMeasure.charFn_zero
assert_no_sorry CylindricalMeasure.ofMeasure
assert_no_sorry CylindricalMeasure.charFn_ofMeasure
assert_no_sorry CylindricalMeasure.ofMeasure_eq_of_extends
assert_no_sorry WeakDual.measurable_eval

assert_pure_kernel CylindricalMeasure.marginal_one_zero
assert_pure_kernel CylindricalMeasure.charFn_zero
assert_pure_kernel CylindricalMeasure.charFn_ofMeasure
assert_pure_kernel CylindricalMeasure.ofMeasure_eq_of_extends
assert_pure_kernel CylindricalMeasure.charFn_eq_charFunctional_of_extends
assert_pure_kernel measurable_mulVec
assert_pure_kernel WeakDual.measurable_evalAt

end PhysProof
