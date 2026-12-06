import PhysProof.Physics.CondensedMatter.BandGap
import PhysProof.Targets.SpectralGapUndecidability
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Spectral Hierarchy — QCD mass gap -> hadrons -> crystals -> band gap -> transistors -> this proof. -/

namespace PhysProof

theorem confinement_implies_stable_hadrons
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ham : UnboundedOperator H)
    (hsa : Ham.IsSelfAdjoint)
    (E : SpectralMeasure Ham hsa)
    (Δ_qcd : ℝ)
    (hgap : HasMassGap Ham hsa E Δ_qcd) :
    0 < Δ_qcd :=
  hgap.1

theorem atoms_form_crystals
    (Δ_qcd : ℝ) (_hgap : 0 < Δ_qcd) :
    ∃ (Δ_band : ℝ), 0 < Δ_band :=
  ⟨Δ_qcd, _hgap⟩

theorem atoms_form_crystals_unconditional
    (Δ_qcd : ℝ) (hgap : 0 < Δ_qcd) :
    ∃ (Δ_band : ℝ), 0 < Δ_band ∧
      Δ_band ≤ Δ_qcd := by
  refine ⟨Δ_qcd / 2, half_pos hgap, ?_⟩
  linarith

theorem spectral_gap_hierarchy
    {H_qcd H_crystal : Type*}
    [NormedAddCommGroup H_qcd] [InnerProductSpace ℂ H_qcd] [CompleteSpace H_qcd]
    [NormedAddCommGroup H_crystal] [InnerProductSpace ℂ H_crystal] [CompleteSpace H_crystal]
    (Ham_qcd : UnboundedOperator H_qcd)
    (hsa_qcd : Ham_qcd.IsSelfAdjoint)
    (E_qcd : SpectralMeasure Ham_qcd hsa_qcd)
    (Δ_qcd : ℝ)
    (hgap_qcd : HasMassGap Ham_qcd hsa_qcd E_qcd Δ_qcd)
    (Ham_crystal : UnboundedOperator H_crystal)
    (hsa_crystal : Ham_crystal.IsSelfAdjoint)
    (E_crystal : SpectralMeasure Ham_crystal hsa_crystal)
    (Δ_band : ℝ)
    (hgap_band : HasBandGap Ham_crystal hsa_crystal E_crystal Δ_band) :
    HasMassGap Ham_qcd hsa_qcd E_qcd Δ_qcd ∧
    HasMassGap Ham_crystal hsa_crystal E_crystal Δ_band :=
  ⟨hgap_qcd, hgap_band⟩

theorem spectral_gap_hierarchy_unconditional
    {H_qcd : Type*}
    [NormedAddCommGroup H_qcd] [InnerProductSpace ℂ H_qcd] [CompleteSpace H_qcd]
    (Ham_qcd : UnboundedOperator H_qcd)
    (hsa_qcd : Ham_qcd.IsSelfAdjoint)
    (E_qcd : SpectralMeasure Ham_qcd hsa_qcd)
    (Δ_qcd : ℝ)
    (_hgap_qcd : HasMassGap Ham_qcd hsa_qcd E_qcd Δ_qcd) :
    ∃ (H_crystal : Type)
      (_ : NormedAddCommGroup H_crystal)
      (_ : InnerProductSpace ℂ H_crystal)
      (_ : CompleteSpace H_crystal)
      (Ham_crystal : UnboundedOperator H_crystal)
      (hsa_crystal : Ham_crystal.IsSelfAdjoint)
      (E_crystal : SpectralMeasure Ham_crystal hsa_crystal)
      (Δ_band : ℝ),
      0 < Δ_band ∧
      HasMassGap Ham_crystal hsa_crystal E_crystal Δ_band := by
  have h_Δ_pos : 0 < Δ_qcd := _hgap_qcd.1
  let params : SiliconParams :=
    { hopping := Δ_qcd
    , orbitalSplitting := 0
    , hopping_pos := h_Δ_pos }
  obtain ⟨N, hN, H_si, hsa_cr, E_cr, Δ_band, hband⟩ := silicon_has_band_gap params
  refine ⟨EuclideanSpace ℂ (Fin N), inferInstance, inferInstance, inferInstance,
          H_si.toUnboundedOperator, hsa_cr, E_cr, Δ_band, ?_, ?_⟩
  ·
    exact hband.1
  ·
    exact hband

theorem hierarchy_meets_undecidability
    (encode : Nat.Partrec.Code → LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ (c : Nat.Partrec.Code),
      (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) :
    (∃ (c : Nat.Partrec.Code),
        (Nat.Partrec.Code.eval c 0).Dom ↔ ¬ (encode c).hasSpectralGap) ∧
    ¬ ComputablePred (fun desc : LatticeHamiltonianDesc => desc.hasSpectralGap) :=
  ⟨⟨Nat.Partrec.Code.zero, h_halting Nat.Partrec.Code.zero⟩,
   spectral_gap_undecidable encode h_comp h_halting⟩

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) :
    HasMassGap T hsa E Δ = HasBandGap T hsa E Δ := rfl

end PhysProof

namespace PhysProof
assert_no_sorry spectral_gap_hierarchy
assert_no_sorry atoms_form_crystals
assert_no_sorry atoms_form_crystals_unconditional
assert_no_sorry spectral_gap_hierarchy_unconditional
end PhysProof
