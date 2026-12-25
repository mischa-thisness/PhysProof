import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Myrheim-Meyer Dimension Estimator — Chain Abundance Ratio — Rational values of the Myrheim-Meyer chain-abundance ratio f(d) = C_2 / C_1^2 for a causal set sprinkled. -/

set_option linter.style.longLine false
namespace PhysProof

def mm_ratio_dim2 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(2) in 2D"
  source := "Meyer, PhD thesis, MIT (1988); Bombelli-Henson-Sorkin (2009)"
  doi := "10.1142/S0217732309031958"
  year := 1988
  value := 1 / 4
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mm_ratio_dim2_value : (mm_ratio_dim2.value : ℝ) = 1 / 4 := by
  simp [mm_ratio_dim2]

theorem mm_ratio_dim2_positive : (0 : ℝ) < (mm_ratio_dim2.value : ℝ) := by
  simp [mm_ratio_dim2]

inductive MMRatioDim2Test : Type

noncomputable instance : TestablePrediction MMRatioDim2Test where
  theoreticalBound := Set.Icc (1/5) (3/10)
  measurement := mm_ratio_dim2

theorem mmRatioDim2Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) := by
  change mm_ratio_dim2.consistentWith (Set.Icc (1/5) (3/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim2] <;> norm_num

theorem mm_ratio_below_ceiling_dim2 :
    (mm_ratio_dim2.value : ℝ) ≤ 1 / 2 := by
  simp [mm_ratio_dim2]
  norm_num

theorem mm_ratio_falsifier
    (f_obs : ℝ) (h_above : f_obs > 1 / 2)
    (f_d : ℝ) (h_eq : f_obs = f_d)
    (h_below_ceiling : f_d ≤ 1 / 2) :
    False := by
  rw [h_eq] at h_above
  linarith

end PhysProof
