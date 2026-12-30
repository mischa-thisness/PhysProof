import PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Monotonicity of Araki Relative Entropy — Araki's monotonicity for subalgebras N ≤ M and nested wedges, restricted to unit vectors cyclic and separating for both algebras; general normal states are not treated. -/

namespace PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open scoped BigOperators ComplexConjugate ComplexOrder NNReal

noncomputable section

universe u

section TruncatedResolvent

def arakiResolventKernel {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ =>
      ((Real.log ((R + Real.exp u) / (ε + Real.exp u)) -
        Real.log ((R + 1) / (ε + 1)) : ℝ) : ℂ))
    (by
      have hR : 0 < R := lt_of_lt_of_le hε hεR
      apply Complex.continuous_ofReal.comp
      refine Continuous.sub ?_ continuous_const
      refine Continuous.log ?_ (fun u => ?_)
      · exact (continuous_const.add Real.continuous_exp).div
          (continuous_const.add Real.continuous_exp)
          (fun u => (add_pos hε (Real.exp_pos u)).ne')
      · exact (div_pos (add_pos hR (Real.exp_pos u)) (add_pos hε (Real.exp_pos u))).ne')
    (Real.log (R / ε))
    (fun u => by
      have hR : 0 < R := lt_of_lt_of_le hε hεR
      have hlog1_nn : 0 ≤ Real.log ((R + Real.exp u) / (ε + Real.exp u)) :=
        Real.log_nonneg ((one_le_div (add_pos hε (Real.exp_pos u))).mpr (by linarith))
      have hlog1_le : Real.log ((R + Real.exp u) / (ε + Real.exp u)) ≤ Real.log (R / ε) := by
        apply Real.log_le_log (div_pos (add_pos hR (Real.exp_pos u)) (add_pos hε (Real.exp_pos u)))
        rw [div_le_div_iff₀ (add_pos hε (Real.exp_pos u)) hε]
        nlinarith [Real.exp_pos u]
      have hlog2_nn : 0 ≤ Real.log ((R + 1) / (ε + 1)) :=
        Real.log_nonneg ((one_le_div (add_pos hε zero_lt_one)).mpr (by linarith))
      have hlog2_le : Real.log ((R + 1) / (ε + 1)) ≤ Real.log (R / ε) := by
        apply Real.log_le_log (div_pos (add_pos hR zero_lt_one) (add_pos hε zero_lt_one))
        rw [div_le_div_iff₀ (add_pos hε zero_lt_one) hε]
        nlinarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

theorem arakiResolventKernel_eq_integral {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (u : ℝ) :
    arakiResolventKernel hε hεR u =
      ((∫ s in ε..R, (if 0 < s then (s + Real.exp u)⁻¹ - (s + 1)⁻¹ else 0) : ℝ) : ℂ) := by
  sorry

def arakiResolventApprox {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) : ℝ :=
  (inner ℂ S.psi (S.D.calculus (arakiResolventKernel hε hεR) S.psi)).re

end TruncatedResolvent

section SubalgebraMonotonicity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem relativeData_graph_le_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    S_N.graph ≤ S_M.graph := by
  sorry

theorem relativeData_A_le_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    S_N.A ≤ S_M.A := by
  sorry

theorem arakiResolventApprox_mono_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    arakiResolventApprox S_N hε hεR ≤ arakiResolventApprox S_M hε hεR := by
  sorry

theorem tendsto_arakiResolventApprox (S : RelativeCyclicSeparatingData H) :
    Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal
          (arakiResolventApprox S
            (inv_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
            ((inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
              (le_add_of_nonneg_left (Nat.cast_nonneg n)))))
      atTop (𝓝 (arakiRelativeEntropy S)) := by
  sorry

theorem arakiRelativeEntropy_mono_of_le
    (S_N S_M : RelativeCyclicSeparatingData H)
    (hNM : S_N.M ≤ S_M.M) (hphi : S_N.phi = S_M.phi) (hpsi : S_N.psi = S_M.psi) :
    arakiRelativeEntropy S_N ≤ arakiRelativeEntropy S_M := by
  sorry

end SubalgebraMonotonicity

section NestedWedges

theorem bicommutantVN_regionAlgebra_mono (m : ℝ) (hm : 0 < m)
    {O₁ O₂ : Set MinkowskiSpace} (hO : O₁ ⊆ O₂) :
    bicommutantVN (regionAlgebra m hm O₁) ≤ bicommutantVN (regionAlgebra m hm O₂) := by
  sorry

theorem shiftedWedgeVN_le_of_subset (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1) :
    shiftedWedgeVN m hm v ≤ shiftedWedgeVN m hm w := by
  sorry

theorem nested_shifted_wedge_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {v w : MinkowskiSpace} (hvw : |v 0 - w 0| ≤ v 1 - w 1)
    (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (hMv : S_v.M = shiftedWedgeVN m hm v) (hMw : S_w.M = shiftedWedgeVN m hm w)
    (hphi : S_v.phi = S_w.phi) (hpsi : S_v.psi = S_w.psi) :
    arakiRelativeEntropy S_v ≤ arakiRelativeEntropy S_w := by
  sorry

theorem nested_poincare_wedge_arakiRelativeEntropy_mono (m : ℝ) (hm : 0 < m)
    {g₁ g₂ : PoincareCover}
    (hW : poincareActOnRegion g₁ rightRindlerWedge ⊆ poincareActOnRegion g₂ rightRindlerWedge)
    (S₁ S₂ : RelativeCyclicSeparatingData (ScalarFockSpace m hm))
    (hM₁ : S₁.M = bicommutantVN (regionAlgebra m hm (poincareActOnRegion g₁ rightRindlerWedge)))
    (hM₂ : S₂.M = bicommutantVN (regionAlgebra m hm (poincareActOnRegion g₂ rightRindlerWedge)))
    (hphi : S₁.phi = S₂.phi) (hpsi : S₁.psi = S₂.psi) :
    arakiRelativeEntropy S₁ ≤ arakiRelativeEntropy S₂ := by
  sorry

end NestedWedges

section ConcreteWitnesses

theorem nested_wedge_proper_inclusion_strict_mono_witness :
    ∃ (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos)),
      S_v.M = shiftedWedgeVN 1 one_pos ![0, 1, 0, 0] ∧
      S_w.M = shiftedWedgeVN 1 one_pos 0 ∧
      S_v.M ≤ S_w.M ∧
      S_v.M ≠ S_w.M ∧
      S_v.phi = S_w.phi ∧
      S_v.psi = S_w.psi ∧
      S_v.A ≤ S_w.A ∧
      S_v.A ≠ S_w.A ∧
      0 < arakiRelativeEntropy S_v ∧
      arakiRelativeEntropy S_v < arakiRelativeEntropy S_w ∧
      arakiRelativeEntropy S_w < ⊤ := by
  sorry

theorem collar_excitation_nested_wedge_witness :
    ∃ (a : ℝ) (f : SchwartzSpace4)
      (S_v S_w : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos)),
      0 < a ∧
      Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge ∧
      Disjoint (Function.support (f : PauliJordan.Position → ℝ))
        (WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, a, 0, 0]) ∧
      S_v.M = shiftedWedgeVN 1 one_pos ![0, a, 0, 0] ∧
      S_w.M = wedgeVN 1 one_pos ∧
      S_v.M ≤ S_w.M ∧
      S_v.M ≠ S_w.M ∧
      S_v.A ≤ S_w.A ∧
      S_v.A ≠ S_w.A ∧
      S_v.phi = vacuum (OneParticleSpace 1 one_pos) ∧
      S_w.phi = vacuum (OneParticleSpace 1 one_pos) ∧
      S_v.psi = wedgeWeylState 1 one_pos f ∧
      S_w.psi = wedgeWeylState 1 one_pos f ∧
      arakiRelativeEntropy S_v = 0 ∧
      0 < arakiRelativeEntropy S_w ∧
      arakiRelativeEntropy S_w < ⊤ := by
  sorry

end ConcreteWitnesses

assert_pure_kernel arakiResolventKernel
assert_pure_kernel arakiResolventApprox

end

end PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
