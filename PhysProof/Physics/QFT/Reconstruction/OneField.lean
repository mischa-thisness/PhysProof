import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! Reconstruction of One Scalar Field — A real scalar Euclidean hierarchy with exponential clustering comes from a Wightman theory with a mass gap, by the proved reconstruction of tensor families. -/

namespace PhysProof

theorem os_reconstruction_family : OSSchwartz.FamilyReconstruction :=
  Bridge.familyReconstruction

theorem os_reconstruction_with_mass_gap_and_nontriviality
    (S : OSSchwartz.Hierarchy) (Δ : ℝ) (hΔ : 0 < Δ) (hS : OSSchwartz.OSAxioms S)
    (hgap : OSSchwartz.HasExponentialClustering S Δ)
    (hconnected : OSSchwartz.HasConnectedTwoPoint S) :
    OSReconstructionWithMassGapProperty S Δ hΔ :=
  os_reconstruction_family.oneField S Δ hΔ hS hgap hconnected

theorem OS_massGap_implies_Wightman_massGap_unconditional
    (S : OSSchwartz.Hierarchy) (Δ : ℝ) (hΔ : 0 < Δ) (hS : OSSchwartz.OSAxioms S)
    (hgap : OSSchwartz.HasExponentialClustering S Δ)
    (hconnected : OSSchwartz.HasConnectedTwoPoint S) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory Unit H_space),
      Nonempty (HermitianCyclicFields qft) ∧ qft.hasMassGap Δ ∧
        OSSchwartz.SchwingerTie S qft := by
  obtain ⟨H, hnag, hips, hcs, qft, hF, _hnt, hgap_w, htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality S Δ hΔ hS hgap hconnected
  exact ⟨H, hnag, hips, hcs, qft, hF, hgap_w, htie⟩

end PhysProof
