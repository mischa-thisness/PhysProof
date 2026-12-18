import PhysProof.Analysis.UnboundedOperator.DiagonalSpectrumOnHilbertBasis
import Mathlib.Util.AssertNoSorry

/-! Diagonal Gap On Hilbert Basis — Proves that a gapped symbol (every c i is 0 or has norm ≥ Δ) forces the spectrum of diagOnBasis b c into {0} ∪ {Δ ≤ ‖z‖}. -/

namespace PhysProof

namespace UnboundedOperator

variable {ι : Type*} [Nonempty ι]

theorem isClosed_gap_set (Δ : ℝ) : IsClosed {z : ℂ | z = 0 ∨ Δ ≤ ‖z‖} := by
  rw [Set.setOf_or]
  exact (isClosed_eq continuous_id continuous_const).union
    (isClosed_le continuous_const continuous_norm)

theorem mulLp_spectral_gap (c : ι → ℂ) (M : ℝ) (hM : ∀ i, ‖c i‖ ≤ M) (Δ : ℝ)
    (hgap : ∀ i, c i = 0 ∨ Δ ≤ ‖c i‖) {z : ℂ}
    (hz : z ∈ spectrum ℂ (mulLp (E := fun _ : ι => ℂ) c M hM)) : z = 0 ∨ Δ ≤ ‖z‖ := by
  rw [mulLp_spectrum] at hz
  exact closure_minimal (by rintro _ ⟨i, rfl⟩; exact hgap i) (isClosed_gap_set Δ) hz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem diagOnBasis_spectral_gap (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (Δ : ℝ) (hgap : ∀ i, c i = 0 ∨ Δ ≤ ‖c i‖) {z : ℂ}
    (hz : z ∈ spectrum ℂ (diagOnBasis b c M hM)) : z = 0 ∨ Δ ≤ ‖z‖ := by
  rw [diagOnBasis_spectrum] at hz
  exact closure_minimal (by rintro _ ⟨i, rfl⟩; exact hgap i) (isClosed_gap_set Δ) hz

theorem diagOnBasis_spectrum_subset_gap (b : HilbertBasis ι ℂ H) (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i, ‖c i‖ ≤ M) (Δ : ℝ) (hgap : ∀ i, c i = 0 ∨ Δ ≤ ‖c i‖) :
    spectrum ℂ (diagOnBasis b c M hM) ⊆ {z : ℂ | z = 0 ∨ Δ ≤ ‖z‖} :=
  fun _ hz => diagOnBasis_spectral_gap b c M hM Δ hgap hz

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.isClosed_gap_set
assert_no_sorry UnboundedOperator.mulLp_spectral_gap
assert_no_sorry UnboundedOperator.diagOnBasis_spectral_gap
assert_no_sorry UnboundedOperator.diagOnBasis_spectrum_subset_gap
end PhysProof
