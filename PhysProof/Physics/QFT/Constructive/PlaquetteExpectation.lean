import PhysProof.Physics.QFT.Constructive.WilsonGibbsMeasure

/-! The plaquette expectation against the Wilson-Gibbs measure — road-003 U4 (the honest half) — the plaquette/Wilson-loop observable (1/N)·Re tr U_p as a genuine integral against. -/

namespace PhysProof
namespace WilsonGibbs

open MeasureTheory WilsonConfiguration Matrix

variable {N : ℕ} {E : Type*} [Fintype E]

theorem abs_re_trace_le (g : GaugeGroup N) :
    |((g : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ (N : ℝ) := by
  have hmem : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).1
  refine (Complex.abs_re_le_norm _).trans ?_
  calc ‖(g : Matrix (Fin N) (Fin N) ℂ).trace‖
      = ‖∑ i, (g : Matrix (Fin N) (Fin N) ℂ) i i‖ := by
        simp [Matrix.trace, Matrix.diag]
    _ ≤ ∑ i, ‖(g : Matrix (Fin N) (Fin N) ℂ) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          UnitaryGroupCompact.norm_entry_le_one N hmem i i
    _ = (N : ℝ) := by simp

noncomputable def plaqObservable (p : Fin 4 → E × Bool)
    (U : ConfigSpace N E) : ℝ :=
  (1 / (N : ℝ)) * ((plaqHolonomy U p : Matrix (Fin N) (Fin N) ℂ).trace).re

theorem continuous_plaqObservable (p : Fin 4 → E × Bool) :
    Continuous (plaqObservable (N := N) (E := E) p) := by
  unfold plaqObservable
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_plaqHolonomy p)).matrix_trace))

theorem abs_plaqObservable_le_one (p : Fin 4 → E × Bool)
    (U : ConfigSpace N E) : |plaqObservable (N := N) p U| ≤ 1 := by
  unfold plaqObservable
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (N : ℝ) by positivity)]
    calc 1 / (N : ℝ) * |((plaqHolonomy U p :
            Matrix (Fin N) (Fin N) ℂ).trace).re|
        ≤ 1 / (N : ℝ) * (N : ℝ) := by
          have := abs_re_trace_le (plaqHolonomy U p)
          gcongr
      _ = 1 := by field_simp

theorem integrable_plaqObservable (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (p : Fin 4 → E × Bool) :
    Integrable (plaqObservable (N := N) p)
      (wilsonGibbs (N := N) (E := E) P β) := by
  haveI := wilsonGibbs_isProbability (N := N) (E := E) P β
  refine Integrable.mono' (integrable_const 1)
    (continuous_plaqObservable p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]
  exact abs_plaqObservable_le_one p U

noncomputable def plaqExpectation (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (p : Fin 4 → E × Bool) : ℝ :=
  ∫ U, plaqObservable p U ∂(wilsonGibbs (N := N) (E := E) P β)

theorem abs_plaqExpectation_le_one (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (p : Fin 4 → E × Bool) :
    |plaqExpectation (N := N) (E := E) P β p| ≤ 1 := by
  haveI := wilsonGibbs_isProbability (N := N) (E := E) P β
  have h := norm_integral_le_of_norm_le_const
    (μ := wilsonGibbs (N := N) (E := E) P β)
    (f := plaqObservable p) (C := 1)
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs]; exact abs_plaqObservable_le_one p U)
  rw [Real.norm_eq_abs] at h
  change |∫ U, plaqObservable p U ∂wilsonGibbs P β| ≤ 1
  simpa [probReal_univ] using h

theorem plaqExpectation_le_one (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (p : Fin 4 → E × Bool) :
    plaqExpectation (N := N) (E := E) P β p ≤ 1 :=
  (abs_le.mp (abs_plaqExpectation_le_one P β p)).2

theorem neg_one_le_plaqExpectation (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (p : Fin 4 → E × Bool) :
    -1 ≤ plaqExpectation (N := N) (E := E) P β p :=
  (abs_le.mp (abs_plaqExpectation_le_one P β p)).1

theorem su2_plaqExpectation_anchor (β : ℝ) :
    |plaqExpectation (N := 2) (E := Fin 8) {anchorPlaquette} β
      anchorPlaquette| ≤ 1 :=
  abs_plaqExpectation_le_one _ _ _

end WilsonGibbs
end PhysProof

namespace PhysProof.WilsonGibbs
assert_no_sorry abs_re_trace_le
assert_no_sorry abs_plaqObservable_le_one
assert_no_sorry integrable_plaqObservable
assert_no_sorry abs_plaqExpectation_le_one
assert_no_sorry su2_plaqExpectation_anchor
end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_pure_kernel abs_re_trace_le
assert_pure_kernel abs_plaqObservable_le_one
assert_pure_kernel integrable_plaqObservable
assert_pure_kernel abs_plaqExpectation_le_one
assert_pure_kernel su2_plaqExpectation_anchor
end PhysProof.WilsonGibbs
