import PhysProof.Physics.QFT.Constructive.LatticeLimitStatementAudit
import PhysProof.Targets.MassGapFromLattice
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The lattice-gap statement audit over the defined 4-D Targets pair — Companion of `PhysProof/Physics/QFT/Constructive/LatticeLimitStatementAudit.lean`. -/

namespace PhysProof.Constructive

namespace LatticeLimitStatementAudit

open Real

theorem targets_near_continuum_iff {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [PhysProof.CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    (N : ℕ) (β : ℝ) (trace : G → ℝ) (n : ℕ) (htrace : Continuous trace)
    (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
        c ≤ PhysProof.latticeMassGap (G := G) (N := N) β a trace n htrace) ↔
      0 < -Real.log
        (PhysProof.transferMatrix_secondEigenvalue (G := G) (N := N) β trace n htrace /
          PhysProof.transferMatrix_largestEigenvalue (G := G) (N := N) β trace n htrace) := by
  set C : ℝ := -Real.log
    (PhysProof.transferMatrix_secondEigenvalue (G := G) (N := N) β trace n htrace /
      PhysProof.transferMatrix_largestEigenvalue (G := G) (N := N) β trace n htrace)
    with hC
  have hgap : ∀ a : ℝ,
      PhysProof.latticeMassGap (G := G) (N := N) β a trace n htrace = C / a := by
    intro a; simp only [PhysProof.latticeMassGap, hC]; ring
  simp only [hgap]
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h a₀ ha₀ le_rfl
    rw [le_div_iff₀ ha₀] at h1
    nlinarith
  · intro hCpos
    refine ⟨C / a₀, div_pos hCpos ha₀, fun a ha hle => ?_⟩
    exact div_le_div_of_nonneg_left hCpos.le ha hle

end LatticeLimitStatementAudit

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry LatticeLimitStatementAudit.targets_near_continuum_iff
end PhysProof.Constructive

namespace PhysProof.Constructive.LatticeLimitStatementAudit
assert_pure_kernel targets_near_continuum_iff
assert_pure_kernel PhysProof.transferMatrix_largestEigenvalue
assert_pure_kernel PhysProof.transferMatrix_secondEigenvalue
assert_pure_kernel PhysProof.latticeMassGap
assert_pure_kernel PhysProof.lattice_massGap_uniform_hbound_unsatisfiable
end PhysProof.Constructive.LatticeLimitStatementAudit
