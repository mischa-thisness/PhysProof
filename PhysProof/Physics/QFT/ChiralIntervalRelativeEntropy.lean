import PhysProof.Physics.QFT.ChiralCurrentHalfLine
import PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Chiral Interval Araki Relative Entropy — Exact 2π ∫ ((R²-x²)/(2R)) T(x) dx formula on bounded intervals via Cayley transport; restricted to 1D chiral massless free U(1) coherent waves, not general normal states. -/

namespace PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.Physics.QFT.ChiralCurrentHalfLine
open scoped BigOperators Matrix ComplexConjugate NNReal

noncomputable section

section IntervalGeometryAndRelativeData

def cayleySL2R (R : ℝ) (hR : 0 < R) : SL2R :=
  ⟨!![Real.sqrt (R / 2), -Real.sqrt (R / 2);
      1 / Real.sqrt (2 * R), 1 / Real.sqrt (2 * R)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : Real.sqrt (2 * R) = 2 * Real.sqrt (R / 2) := by
      have h1 : 2 * R = 4 * (R / 2) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hspos : 0 < Real.sqrt (R / 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hsq]
    field_simp [hspos.ne']
    ring⟩

def intervalModularSL2R (R : ℝ) (hR : 0 < R) (s : ℝ) : SL2R :=
  ⟨!![Real.cosh (s / 2), R * Real.sinh (s / 2);
      R⁻¹ * Real.sinh (s / 2), Real.cosh (s / 2)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmul : R * Real.sinh (s / 2) * (R⁻¹ * Real.sinh (s / 2)) = Real.sinh (s / 2) ^ 2 := by
      field_simp [hR.ne']
    rw [hmul, ← sq, Real.cosh_sq_sub_sinh_sq]⟩

def intervalCayleyFockEquiv (R : ℝ) (hR : 0 < R) :
    ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace :=
  chiralMobiusFockEquiv (cayleySL2R R hR)

def intervalModularEnergy (R : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x

def boundedIntervalModularEnergy (a b : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Ioo a b, ((b - x) * (x - a) / (b - a)) * chiralEnergyDensity f x

def intervalCutRelativeData (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioo (-R) R) isOpen_Ioo ⟨0, show -R < 0 by linarith, hR⟩
    ⟨Ioi R, isOpen_Ioi, ⟨R + 1, show R < R + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f

def intervalPairRelativeData (R : ℝ) (hR : 0 < R) (f g : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionPairRelativeData (Ioo (-R) R) isOpen_Ioo ⟨0, show -R < 0 by linarith, hR⟩
    ⟨Ioi R, isOpen_Ioi, ⟨R + 1, show R < R + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f g

def boundedIntervalCutRelativeData (a b : ℝ) (hab : a < b) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioo a b) isOpen_Ioo
    ⟨(a + b) / 2, show a < (a + b) / 2 by linarith, show (a + b) / 2 < b by linarith⟩
    ⟨Ioi b, isOpen_Ioi, ⟨b + 1, show b < b + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f

end IntervalGeometryAndRelativeData

section MainIntervalStatements

theorem cayleySL2R_maps_halfLine_to_interval (R : ℝ) (hR : 0 < R) :
    mobiusReal (cayleySL2R R hR) '' Ioi (0 : ℝ) = Ioo (-R) R ∧
    (∀ y : ℝ, 0 < y → mobiusReal (cayleySL2R R hR) y = R * (y - 1) / (y + 1)) := by
  sorry

theorem cayleySL2R_conj_dilation_eq_intervalModular (R : ℝ) (hR : 0 < R) (s : ℝ) :
    cayleySL2R R hR * dilationSL2R s * (cayleySL2R R hR)⁻¹ = intervalModularSL2R R hR s := by
  sorry

theorem intervalCayleyFockEquiv_conj_halfLineVN (R : ℝ) (hR : 0 < R) :
    conjVonNeumannAlgebra (intervalCayleyFockEquiv R hR) (chiralRegionVN (Ioi (0 : ℝ))) =
      chiralRegionVN (Ioo (-R) R) := by
  sorry

theorem interval_modular_flow_and_haag_duality (R : ℝ) (hR : 0 < R) :
    (∃ S : StandardModularData ChiralFockSpace,
      S.M = chiralRegionVN (Ioo (-R) R) ∧
      S.xi = chiralVacuum ∧
      (∀ (t : ℝ) (x : ChiralFockSpace),
        S.D.unitary t x =
          chiralMobiusFockEquiv (intervalModularSL2R R hR (-2 * Real.pi * t)) x)) ∧
    ((chiralRegionVN (Ioo (-R) R)).commutant : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) =
      (chiralRegionVN (Iio (-R) ∪ Ioi R) : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
  sorry

theorem interval_coherent_arakiRelativeEntropy (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    chiralWeylUnitary f ∈ chiralRegionVN (Ioo (-R) R) ∧
    0 ≤ intervalModularEnergy R f ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) < ⊤ ∧
    (arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ↔ f = 0) := by
  sorry

theorem interval_cut_coherent_arakiRelativeEntropy (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    0 ≤ intervalModularEnergy R f ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) < ⊤ ∧
    (arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ↔
      ∀ x ∈ Ioo (-R) R, deriv (f : ℝ → ℝ) x = 0) := by
  sorry

theorem boundedInterval_cut_coherent_arakiRelativeEntropy (a b : ℝ) (hab : a < b)
    (f : ChiralTestFn) :
    0 ≤ boundedIntervalModularEnergy a b f ∧
    arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo a b, ((b - x) * (x - a) / (b - a)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) < ⊤ ∧
    (arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) = 0 ↔
      ∀ x ∈ Ioo a b, deriv (f : ℝ → ℝ) x = 0) := by
  sorry

theorem interval_coherent_pair_arakiRelativeEntropy (R : ℝ) (hR : 0 < R)
    (f g : ChiralTestFn) :
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) =
      ENNReal.ofReal (intervalModularEnergy R (f - g)) ∧
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) =
      arakiRelativeEntropy (intervalPairRelativeData R hR g f) ∧
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) < ⊤ := by
  sorry

theorem interval_exterior_support_arakiRelativeEntropy_zero (R : ℝ) (hR : 0 < R)
    (f : ChiralTestFn) (hext : ∀ x ∈ Ioo (-R) R, f x = 0) :
    arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ∧
    intervalModularEnergy R f = 0 := by
  sorry

theorem interval_arakiRelativeEntropy_mono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    (f : ChiralTestFn) :
    arakiRelativeEntropy (intervalCutRelativeData R₁ hR₁ f) ≤
      arakiRelativeEntropy (intervalCutRelativeData R₂ (lt_of_lt_of_le hR₁ hR₁₂) f) := by
  sorry

theorem interval_arakiRelativeEntropy_strictMono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (f : ChiralTestFn) (hne : ∃ x ∈ Ioo (-R₂) R₂, deriv (f : ℝ → ℝ) x ≠ 0) :
    arakiRelativeEntropy (intervalCutRelativeData R₁ hR₁ f) <
      arakiRelativeEntropy (intervalCutRelativeData R₂ (lt_trans hR₁ hR₁₂) f) := by
  sorry

theorem interval_bekenstein_energy_bound (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    (arakiRelativeEntropy (intervalCutRelativeData R hR f)).toReal ≤
      Real.pi * R * ∫ x in Ioo (-R) R, chiralEnergyDensity f x ∧
    Real.pi * R * ∫ x in Ioo (-R) R, chiralEnergyDensity f x ≤
      Real.pi * R * ∫ x : ℝ, chiralEnergyDensity f x := by
  sorry

theorem interval_to_halfLine_limit (f : ChiralTestFn) (L : ℕ → ℝ)
    (hLpos : ∀ n : ℕ, 0 < L n) (hLtop : Tendsto L atTop atTop) :
    Tendsto
      (fun n : ℕ => (arakiRelativeEntropy
        (boundedIntervalCutRelativeData 0 (L n) (hLpos n) f)).toReal)
      atTop (𝓝 (chiralHalfLineModularEnergy 0 f)) := by
  sorry

theorem interval_compact_wave_nonzero_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Ioo (-1 : ℝ) 1 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) <
        arakiRelativeEntropy (intervalCutRelativeData 2 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 2 (by norm_num) f) < ⊤ := by
  sorry

theorem interval_gaussian_boundary_cutting_witness :
    ∃ f : ChiralTestFn,
      (∀ x : ℝ, f x = Real.exp (-(x ^ 2))) ∧
      f (-1) ≠ 0 ∧
      f 1 ≠ 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) <
        arakiRelativeEntropy (halfLineCutRelativeData f) ∧
      arakiRelativeEntropy (halfLineCutRelativeData f) = ENNReal.ofReal (Real.pi / 2) := by
  sorry

theorem interval_constant_plateau_zero_entropy_control :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, f x = 1) ∧
      chiralOneParticleMap f ≠ 0 ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) < ⊤ := by
  sorry

theorem interval_exterior_wave_zero_entropy_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Ioo (2 : ℝ) 4 ∧
      chiralOneParticleMap f ≠ 0 ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) < ⊤ := by
  sorry

end MainIntervalStatements

assert_pure_kernel cayleySL2R
assert_pure_kernel intervalModularSL2R
assert_pure_kernel intervalCayleyFockEquiv
assert_pure_kernel intervalModularEnergy
assert_pure_kernel boundedIntervalModularEnergy
assert_pure_kernel intervalCutRelativeData
assert_pure_kernel intervalPairRelativeData
assert_pure_kernel boundedIntervalCutRelativeData

end

end PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy
