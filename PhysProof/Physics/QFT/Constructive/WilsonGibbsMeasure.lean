import PhysProof.Physics.QFT.Constructive.WilsonConfiguration
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Wilson-Gibbs measure, constructed — road-003 U3 — the Wilson-Gibbs measure dμ_β = Z⁻¹·exp(−β·S)·d(product Haar) as a CONSTRUCTED probability measure. -/

namespace PhysProof
namespace WilsonGibbs

open MeasureTheory WilsonConfiguration Matrix

section Generic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem exists_abs_le (S : X → ℝ) (hS : Continuous S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |S x| ≤ M := by
  have h1 : IsCompact (Set.range fun x => |S x|) := isCompact_range hS.abs
  obtain ⟨r, hr⟩ := h1.isBounded.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun x => ?_⟩
  have hx := hr (Set.mem_range_self x)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_abs] at hx
  exact hx.trans (le_max_left _ _)

theorem gibbsDensity_integrable (S : X → ℝ) (hS : Continuous S) (β : ℝ) :
    Integrable (fun x => Real.exp (-β * S x)) μ := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le S hS
  have hc : Continuous fun x => Real.exp (-β * S x) := by fun_prop
  refine Integrable.mono' (integrable_const (Real.exp (|β| * M)))
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc -β * S x ≤ |(-β) * S x| := le_abs_self _
    _ = |β| * |S x| := by rw [abs_mul, abs_neg]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left (hM x) (abs_nonneg β)

noncomputable def partitionZ (S : X → ℝ) (β : ℝ) : ℝ :=
  ∫ x, Real.exp (-β * S x) ∂μ

theorem partitionZ_pos (S : X → ℝ) (hS : Continuous S) (β : ℝ) :
    0 < partitionZ μ S β := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le S hS
  have hlow : ∀ x, Real.exp (-(|β| * M)) ≤ Real.exp (-β * S x) := by
    intro x
    apply Real.exp_le_exp.mpr
    have : -β * S x ≥ -|(-β) * S x| := neg_abs_le _
    calc -(|β| * M) ≤ -|(-β) * S x| := by
          rw [abs_mul, abs_neg]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg β))
      _ ≤ -β * S x := this
  have hint := gibbsDensity_integrable μ S hS β
  have hmono : ∫ x, Real.exp (-(|β| * M)) ∂μ ≤ ∫ x, Real.exp (-β * S x) ∂μ :=
    integral_mono (integrable_const _) hint hlow
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

noncomputable def gibbsMeasure (S : X → ℝ) (β : ℝ) : Measure X :=
  (ENNReal.ofReal (partitionZ μ S β))⁻¹ •
    μ.withDensity fun x => ENNReal.ofReal (Real.exp (-β * S x))

theorem gibbsMeasure_isProbability (S : X → ℝ) (hS : Continuous S) (β : ℝ) :
    IsProbabilityMeasure (gibbsMeasure μ S β) := by
  constructor
  have hint := gibbsDensity_integrable μ S hS β
  have hmass : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-β * S x)))
      Set.univ = ENNReal.ofReal (partitionZ μ S β) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
  rw [gibbsMeasure, Measure.smul_apply, hmass, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (partitionZ_pos μ S hS β)).ne'
    ENNReal.ofReal_ne_top

end Generic

section Wilson

variable {N : ℕ} {E : Type*} [Fintype E]

def edgeFactor (U : ConfigSpace N E) (eb : E × Bool) : GaugeGroup N :=
  if eb.2 then U eb.1 else (U eb.1)⁻¹

omit [Fintype E] in
theorem continuous_edgeFactor (eb : E × Bool) :
    Continuous fun U : ConfigSpace N E => edgeFactor U eb := by
  unfold edgeFactor
  by_cases h : eb.2
  · simpa [h] using (continuous_apply eb.1)
  · simpa [h] using (continuous_apply (A := fun _ : E => GaugeGroup N) eb.1).fun_inv

def plaqHolonomy (U : ConfigSpace N E) (p : Fin 4 → E × Bool) : GaugeGroup N :=
  edgeFactor U (p 0) * edgeFactor U (p 1) * edgeFactor U (p 2)
    * edgeFactor U (p 3)

omit [Fintype E] in
theorem continuous_plaqHolonomy (p : Fin 4 → E × Bool) :
    Continuous fun U : ConfigSpace N E => plaqHolonomy U p := by
  unfold plaqHolonomy
  exact (((continuous_edgeFactor (p 0)).mul
    (continuous_edgeFactor (p 1))).mul
    (continuous_edgeFactor (p 2))).mul
    (continuous_edgeFactor (p 3))

noncomputable def wilsonGibbsAction (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace N E) : ℝ :=
  ∑ p ∈ P, (1 - (1 / (N : ℝ))
    * ((plaqHolonomy U p : Matrix (Fin N) (Fin N) ℂ).trace).re)

omit [Fintype E] in
theorem continuous_wilsonGibbsAction (P : Finset (Fin 4 → E × Bool)) :
    Continuous (wilsonGibbsAction (N := N) (E := E) P) := by
  unfold wilsonGibbsAction
  refine continuous_finsetSum _ fun p _ => ?_
  refine Continuous.sub continuous_const (Continuous.mul continuous_const ?_)
  exact Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_plaqHolonomy p)).matrix_trace)

noncomputable def wilsonGibbs (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    Measure (ConfigSpace N E) :=
  gibbsMeasure (configMeasure N E) (wilsonGibbsAction P) β

theorem wilsonGibbs_isProbability (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    IsProbabilityMeasure (wilsonGibbs (N := N) (E := E) P β) :=
  gibbsMeasure_isProbability _ _ (continuous_wilsonGibbsAction P) β

theorem wilsonPartitionZ_pos (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    0 < partitionZ (configMeasure N E) (wilsonGibbsAction (N := N) P) β :=
  partitionZ_pos _ _ (continuous_wilsonGibbsAction P) β

def anchorPlaquette : Fin 4 → Fin 8 × Bool :=
  ![((0 : Fin 8), true), ((1 : Fin 8), true),
    ((2 : Fin 8), false), ((3 : Fin 8), false)]

theorem su2_wilsonGibbs_anchor (β : ℝ) :
    IsProbabilityMeasure
      (wilsonGibbs (N := 2) (E := Fin 8) {anchorPlaquette} β) :=
  wilsonGibbs_isProbability {anchorPlaquette} β

end Wilson

end WilsonGibbs
end PhysProof

namespace PhysProof.WilsonGibbs
assert_no_sorry gibbsDensity_integrable
assert_no_sorry partitionZ_pos
assert_no_sorry gibbsMeasure_isProbability
assert_no_sorry continuous_wilsonGibbsAction
assert_no_sorry wilsonGibbs_isProbability
assert_no_sorry su2_wilsonGibbs_anchor
end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_pure_kernel gibbsDensity_integrable
assert_pure_kernel partitionZ_pos
assert_pure_kernel gibbsMeasure_isProbability
assert_pure_kernel continuous_wilsonGibbsAction
assert_pure_kernel wilsonGibbs_isProbability
assert_pure_kernel su2_wilsonGibbs_anchor
end PhysProof.WilsonGibbs
