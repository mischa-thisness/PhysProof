import Mathlib.Util.AssertNoSorry
import OAI.Analysis.InterpolatedFactors.Interpolation
import PhysProof.Util.AssertPureKernel

/-! Interpolated Free Group Factors Bridge — Universal isomorphism of interpolated free group factors L(F_r) for r > 1, fundamental group R_>0, and amplification formula. -/

namespace PhysProof.Analysis.SpectralTheory.InterpolatedFactors

open scoped ENNReal

noncomputable section

theorem interpolated_free_group_factors_all_isomorphic
    (m n : OAI.FreeGroupFactorMain.Interpolation.Model) (hm : m.Valid) (hn : n.Valid) :
    Nonempty (m.Iso n) :=
  OAI.FreeGroupFactorMain.Interpolation.Model.allIsomorphic m n hm hn

theorem interpolated_free_group_factor_fundamental_group_eq_pos
    (m : OAI.FreeGroupFactorMain.Interpolation.Model) (hm : m.Valid) :
    m.fundamentalGroup = Set.Ioi (0 : ℝ) :=
  OAI.FreeGroupFactorMain.Interpolation.Model.fundamentalGroup_eq m hm

theorem interpolated_free_group_factor_amplification_formula
    (r : ℝ) (hr : 1 < r) (t : ℝ) (ht : 0 < t)
    (p : OAI.FreeGroupFactorMain.Interpolation.interpolatedStabilization (ENNReal.ofReal r))
    (hp : IsStarProjection p)
    (hpτ : OAI.FreeGroupFactorMain.Interpolation.interpolatedProjectionTrace
      (ENNReal.ofReal r) p = ENNReal.ofReal t) :
    Nonempty (OAI.FreeGroupFactorMain.Amplification.NormalTracialEquiv
      (OAI.FreeGroupFactorMain.Amplification.normalizedCornerTrace
        (OAI.FreeGroupFactorMain.Interpolation.interpolatedStabilizationTrace
          (ENNReal.ofReal r)) t p hp)
      (OAI.FreeGroupFactorMain.Interpolation.interpolatedTrace
        (ENNReal.ofReal (1 + (r - 1) / t ^ 2)))
      (OAI.FreeGroupFactorMain.Amplification.cornerTopology
        (OAI.FreeGroupFactorMain.Interpolation.interpolatedStabilizationTopology
          (ENNReal.ofReal r)) p hp)
      (OAI.FreeGroupFactorMain.Interpolation.interpolatedTopology
        (ENNReal.ofReal (1 + (r - 1) / t ^ 2)))) :=
  OAI.FreeGroupFactorMain.Interpolation.interpolationAmplificationFormula r hr t ht p hp hpτ

assert_no_sorry interpolated_free_group_factors_all_isomorphic
assert_pure_kernel interpolated_free_group_factors_all_isomorphic
assert_no_sorry interpolated_free_group_factor_fundamental_group_eq_pos
assert_pure_kernel interpolated_free_group_factor_fundamental_group_eq_pos
assert_no_sorry interpolated_free_group_factor_amplification_formula
assert_pure_kernel interpolated_free_group_factor_amplification_formula

end

end PhysProof.Analysis.SpectralTheory.InterpolatedFactors
