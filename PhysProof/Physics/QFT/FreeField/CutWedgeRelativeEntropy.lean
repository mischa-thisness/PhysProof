import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Physics.Gravity.CurvedFieldConservation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Cut-Wedge Coherent Araki Relative Entropy — Exact half-space boost energy for every Schwartz wave and shifted wedge; restricted to flat 4D free massive scalar coherent states. -/

namespace PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.CurvedFieldConservation PhysProof.CurvedNullToTensor
open scoped BigOperators ComplexConjugate NNReal

noncomputable section

open PauliJordan (Position Momentum)

section ClassicalWaveAndEnergy

def spacetimePoint (t : ℝ) (x : Momentum) : MinkowskiSpace :=
  Fin.cons t (WithLp.ofLp x)

def canonicalWaveScale : ℝ :=
  1 / Real.sqrt (2 * Real.pi)

def classicalWaveFourier (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) : ℂ :=
  ∫ p : Momentum,
    Complex.exp
      ((2 * Real.pi * inner ℝ (WithLp.toLp 2 z) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p)
    ∂(massShellMeasure m hm)

def classicalWave (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) : ℝ :=
  canonicalWaveScale * (2 * (classicalWaveFourier m hm f z).im)

def classicalMassPotential (m : ℝ) (u : ℝ) : ℝ :=
  (2 * Real.pi * m) ^ 2 * u ^ 2 / 2

def classicalWaveStressEnergy (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) (z : MinkowskiSpace) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  scalarStressEnergy
    (fun _ : MinkowskiSpace => minkowskiMat (d := 4))
    (classicalWave m hm f)
    (classicalMassPotential m)
    z

def rightHalfSpace (v : MinkowskiSpace) : Set Momentum :=
  {x : Momentum | v 1 < x 0}

def leftHalfSpace (v : MinkowskiSpace) : Set Momentum :=
  {x : Momentum | x 0 < v 1}

def cutWedgeModularEnergy (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4) : ℝ :=
  2 * Real.pi *
    ∫ x : Momentum in rightHalfSpace v,
      (x 0 - v 1) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) x) 0 0

def cutLeftWedgeModularEnergy (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) (f : SchwartzSpace4) :
    ℝ :=
  2 * Real.pi *
    ∫ x : Momentum in leftHalfSpace v,
      (v 1 - x 0) * classicalWaveStressEnergy m hm f (spacetimePoint (v 0) x) 0 0

end ClassicalWaveAndEnergy

section CutWedgeRelativeData

def shiftedLeftRindlerWedge (v : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | |x 0 - v 0| < -(x 1 - v 1)}

def shiftedLeftWedgeVN (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (shiftedLeftRindlerWedge v))

def poincareWedgeVN (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    VonNeumannAlgebra (ScalarFockSpace m hm) :=
  bicommutantVN (regionAlgebra m hm (poincareActOnRegion g rightRindlerWedge))

theorem wedgeWeylUnitary_normalizes_regionAlgebra (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ regionAlgebra m hm O) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈ regionAlgebra m hm O := by
  sorry

theorem wedgeWeylUnitary_normalizes_bicommutant (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hA : A ∈ bicommutantVN (regionAlgebra m hm O)) :
    wedgeWeylUnitary m hm f * A * star (wedgeWeylUnitary m hm f) ∈
      bicommutantVN (regionAlgebra m hm O) := by
  sorry

theorem poincareWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ poincareWedgeVN m hm g ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  sorry

theorem poincareWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (g : PoincareCover) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ poincareWedgeVN m hm g → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  sorry

theorem shiftedWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  sorry

theorem shiftedWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  sorry

theorem shiftedLeftWedgeVN_vacuum_cyclic (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ shiftedLeftWedgeVN m hm v ∧ a (vacuum (OneParticleSpace m hm)) = h} := by
  sorry

theorem shiftedLeftWedgeVN_vacuum_separating (m : ℝ) (hm : 0 < m) (v : MinkowskiSpace) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ shiftedLeftWedgeVN m hm v → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0 := by
  sorry

theorem regionBicommutant_wedgeWeylState_cyclic (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hcyc : Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (vacuum (OneParticleSpace m hm)) = h}) :
    Dense {h : ScalarFockSpace m hm |
      ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
        a ∈ bicommutantVN (regionAlgebra m hm O) ∧ a (wedgeWeylState m hm f) = h} := by
  sorry

theorem regionBicommutant_wedgeWeylState_separating (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hsep : ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (vacuum (OneParticleSpace m hm)) = 0 → a = 0) :
    ∀ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ bicommutantVN (regionAlgebra m hm O) → a (wedgeWeylState m hm f) = 0 → a = 0 := by
  sorry

def shiftedWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedWedgeVN m hm v
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := shiftedWedgeVN_vacuum_cyclic m hm v
  separating_phi := shiftedWedgeVN_vacuum_separating m hm v
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f
      (shiftedWedgeVN_vacuum_separating m hm v)

def shiftedLeftWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedLeftWedgeVN m hm v
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := shiftedLeftWedgeVN_vacuum_cyclic m hm v
  separating_phi := shiftedLeftWedgeVN_vacuum_separating m hm v
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f
      (shiftedLeftWedgeVN_vacuum_separating m hm v)

def poincareWedgeCutRelativeData (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := poincareWedgeVN m hm g
  phi := vacuum (OneParticleSpace m hm)
  psi := wedgeWeylState m hm f
  norm_phi := vacuum_norm _
  norm_psi := wedgeWeylState_norm m hm f
  cyclic_phi := poincareWedgeVN_vacuum_cyclic m hm g
  separating_phi := poincareWedgeVN_vacuum_separating m hm g
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f
      (poincareWedgeVN_vacuum_separating m hm g)

end CutWedgeRelativeData

section CutWedgeEntropyMain

theorem shifted_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) < ⊤ := by
  sorry

theorem shifted_left_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v f ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v f) ∧
    arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f) < ⊤ := by
  sorry

theorem poincare_wedge_cut_coherent_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) < ⊤ := by
  sorry

theorem poincare_null_shifted_wedge_cut_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ f)) ∧
    arakiRelativeEntropy (poincareWedgeCutRelativeData m hm gs f) < ⊤ := by
  sorry

end CutWedgeEntropyMain

section MandatoryControlsAndWitnesses

theorem cut_wedge_supp_right_recovers_shifted_coherent (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfWv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      arakiRelativeEntropy (shiftedWedgeWeylRelativeData m hm v f hfWv) ∧
    cutWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) =
      ENNReal.ofReal (wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f) := by
  sorry

theorem cut_wedge_supp_left_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4)
    (hfLv : Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) = 0 ∧
    cutWedgeModularEnergy m hm v f = 0 := by
  sorry

theorem cut_wedge_sub_opposite_eq_full_boost_energy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f : SchwartzSpace4) :
    (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f)).toReal -
      (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v f)).toReal =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f ∧
    cutWedgeModularEnergy m hm v f - cutLeftWedgeModularEnergy m hm v f =
      wedgeCoherentModularEnergy m hm f - wedgeShiftEnergyFlux m hm v f := by
  sorry

theorem cut_wedge_sub_opposite_zero_eq_boost_generator (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) :
    ∃ hdom : wedgeWeylState m hm f ∈ (fockBoostGroup m hm).generator.domain,
      (arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f)).toReal -
        (arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm 0 f)).toReal =
        -(inner ℂ (wedgeWeylState m hm f)
          ((fockBoostGroup m hm).generator.toFun ⟨wedgeWeylState m hm f, hdom⟩)).re := by
  sorry

theorem cut_wave_origin_strictly_positive_both_wedges_witness :
    ∃ f : SchwartzSpace4,
      f 0 ≠ 0 ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support (f : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      0 < cutWedgeModularEnergy 1 one_pos 0 f ∧
      0 < cutLeftWedgeModularEnergy 1 one_pos 0 f ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 f) < ⊤ ∧
      0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 f) ∧
      arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 f) < ⊤ := by
  sorry

theorem cut_wedge_supp_right_nonzero_witness :
    ∃ (f : SchwartzSpace4)
      (hfW1 : Function.support (f : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedRindlerWedge ![0, 1, 0, 0]),
      massShellRestriction 1 one_pos f ≠ 0 ∧
      0 < cutWedgeModularEnergy 1 one_pos ![0, 1, 0, 0] f ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos ![0, 1, 0, 0] f) =
        arakiRelativeEntropy (shiftedWedgeWeylRelativeData 1 one_pos ![0, 1, 0, 0] f hfW1) := by
  sorry

theorem cut_wedge_supp_left_nonzero_state_witness :
    ∃ (g : SchwartzSpace4),
      Function.support (g : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 ∧
      massShellRestriction 1 one_pos g ≠ 0 ∧
      arakiRelativeEntropy (shiftedWedgeCutRelativeData 1 one_pos 0 g) = 0 ∧
      cutWedgeModularEnergy 1 one_pos 0 g = 0 ∧
      0 < arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData 1 one_pos 0 g) := by
  sorry

end MandatoryControlsAndWitnesses

assert_pure_kernel spacetimePoint
assert_pure_kernel canonicalWaveScale
assert_pure_kernel classicalWaveFourier
assert_pure_kernel classicalWave
assert_pure_kernel classicalMassPotential
assert_pure_kernel classicalWaveStressEnergy
assert_pure_kernel rightHalfSpace
assert_pure_kernel leftHalfSpace
assert_pure_kernel cutWedgeModularEnergy
assert_pure_kernel cutLeftWedgeModularEnergy
assert_pure_kernel shiftedLeftRindlerWedge
assert_pure_kernel shiftedLeftWedgeVN
assert_pure_kernel poincareWedgeVN

end

end PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
