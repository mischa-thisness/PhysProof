import PhysProof.Physics.Quantum.FreeKinetic

/-! A bounded kinetic inverse preserving Schwartz inputs — The reciprocal of `1 + 2 π² ‖p‖²` is bounded by one. -/

noncomputable section
namespace PhysProof.HydrogenForm
open MeasureTheory CoulombAtom

def kineticInverseSymbol (p : Space) : ℂ :=
  ((1 + 2 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ)⁻¹ : ℝ)

theorem kineticInverseSymbol_temperate : kineticInverseSymbol.HasTemperateGrowth := by
  have hd : (fun p : Space => Real.sqrt (2 * Real.pi ^ 2) • p).HasTemperateGrowth := by
    fun_prop
  have ht := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Space (-1)).comp hd
  have hn (p : Space) : ‖Real.sqrt (2 * Real.pi ^ 2) • p‖ ^ 2 =
      2 * Real.pi ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  convert Function.Complex.hasTemperateGrowth_ofReal.comp ht using 1
  funext p
  simp only [Function.comp_apply, kineticInverseSymbol, Real.rpow_neg_one, hn]

theorem kineticInverseSymbol_measurable : Measurable kineticInverseSymbol := by
  unfold kineticInverseSymbol
  fun_prop

theorem kineticInverseSymbol_norm_le (p : Space) : ‖kineticInverseSymbol p‖ ≤ 1 := by
  unfold kineticInverseSymbol
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

theorem kineticInverseSymbol_cancel (p : Space) :
    (1 + kineticSymbol p) * kineticInverseSymbol p = 1 := by
  have hp : (1 + 2 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hc : ((1 + 2 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hp
  change (1 + ((2 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ) : ℂ)) *
    (((1 + 2 * Real.pi ^ 2 * ‖p‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1
  rw [Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact mul_inv_cancel₀ hc

def kineticInverse : CoulombHilbert →L[ℂ] CoulombHilbert :=
  UnboundedOperator.mulL2 kineticInverseSymbol_measurable
    (Filter.Eventually.of_forall kineticInverseSymbol_norm_le) zero_le_one

def kineticInverseTest (f : SchwartzMap Space ℂ) : SchwartzMap Space ℂ :=
  SchwartzMap.smulLeftCLM ℂ kineticInverseSymbol f

theorem kineticInverseTest_apply (f : SchwartzMap Space ℂ) (p : Space) :
    kineticInverseTest f p = kineticInverseSymbol p * f p := by
  exact SchwartzMap.smulLeftCLM_apply_apply kineticInverseSymbol_temperate f p

theorem kineticInverse_embedding (f : SchwartzMap Space ℂ) :
    kineticInverse (schwartzEmbedding f) = schwartzEmbedding (kineticInverseTest f) := by
  apply Lp.ext
  filter_upwards [UnboundedOperator.mulL2_coeFn kineticInverseSymbol_measurable
    (Filter.Eventually.of_forall kineticInverseSymbol_norm_le) zero_le_one
    (schwartzEmbedding f), f.coeFn_toLp (p := 2) (by norm_num) volume,
    (kineticInverseTest f).coeFn_toLp (p := 2) (by norm_num) volume] with p hb hf hk
  change (kineticInverse (schwartzEmbedding f) : Space → ℂ) p =
    kineticInverseSymbol p * (schwartzEmbedding f : Space → ℂ) p at hb
  change (kineticInverse (schwartzEmbedding f) : Space → ℂ) p =
    ((kineticInverseTest f).toLp 2 volume : Space → ℂ) p
  rw [hb, hk]
  change kineticInverseSymbol p * ((f.toLp 2 volume : Space → ℂ) p) = _
  rw [hf, kineticInverseTest_apply]

example : ‖kineticInverseSymbol 0‖ ≤ 1 := kineticInverseSymbol_norm_le 0
assert_pure_kernel kineticInverseSymbol_temperate
assert_pure_kernel kineticInverseSymbol_measurable
assert_pure_kernel kineticInverseSymbol_norm_le
assert_pure_kernel kineticInverseSymbol_cancel
assert_pure_kernel kineticInverseTest_apply
assert_pure_kernel kineticInverse_embedding
end PhysProof.HydrogenForm
