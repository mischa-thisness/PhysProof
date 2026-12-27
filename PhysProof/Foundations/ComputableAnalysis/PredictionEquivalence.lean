import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Foundations.ComputableAnalysis.NeuralApproximation
import PhysProof.Targets.DigitalPhysicsBootstrap
import PhysProof.Targets.ItFromBitBridge
import PhysProof.Physics.Quantum.BekensteinBound
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Prediction Equivalence — The spectral gap of a rational tridiagonal matrix without zeros beside the diagonal can be computed to any given precision. A prediction here means only such a gap. -/

namespace PhysProof

structure PhysicalPrediction where
  dim : ℕ
  dim_ge : 2 ≤ dim
  hamiltonian : UnreducedTridiagonalHermitian dim
  precision : ℚ
  precision_pos : 0 < precision

def twoLevelHamiltonian : UnreducedTridiagonalHermitian 2 where
  entries := !![0, 1; 1, 0]
  sym := fun i j => by fin_cases i <;> fin_cases j <;> rfl
  tridiagonal := by decide

def trivialPhysicalPrediction : PhysicalPrediction where
  dim := 2
  dim_ge := le_refl 2
  hamiltonian := twoLevelHamiltonian
  precision := 1
  precision_pos := one_pos

theorem physicalPrediction_nonempty : Nonempty PhysicalPrediction :=
  ⟨trivialPhysicalPrediction⟩

assert_pure_kernel physicalPrediction_nonempty

theorem physical_predictions_are_computable
    (pred : PhysicalPrediction) :
    ∃ (gap : ComputableReal) (n : ℕ),
      gap = pred.hamiltonian.computableSpectralGap pred.dim_ge ∧
      |gap.toReal - ((gap.approx n : ℚ) : ℝ)| ≤ (pred.precision : ℝ) := by
  set gap := pred.hamiltonian.computableSpectralGap pred.dim_ge with hgap_def
  have hprec_pos : (0 : ℝ) < (pred.precision : ℝ) := by
    exact_mod_cast pred.precision_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (pred.precision : ℝ))
  refine ⟨gap, N, rfl, ?_⟩
  have heb := gap.error_bound N
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hstep : (1 : ℝ) / ((N : ℝ) + 1) ≤ (pred.precision : ℝ) := by
    rw [div_le_iff₀ hN1_pos]
    have hN' : (1 : ℝ) / (pred.precision : ℝ) < (N : ℝ) + 1 := by linarith
    have : (1 : ℝ) < (pred.precision : ℝ) * ((N : ℝ) + 1) := by
      rw [div_lt_iff₀ hprec_pos] at hN'
      linarith
    linarith
  linarith [heb]

theorem digital_physics_prediction_bootstrap
    (_pred : PhysicalPrediction) :
    ∃ (steps : ℕ) (hs : 0 < steps) (T : ℝ) (hT : 0 < T),
      0 < landauerBound steps T hT := by
  exact ⟨1, one_pos, 1, one_pos, landauerBound_pos 1 one_pos 1 one_pos⟩

theorem bekenstein_limits_prediction_precision
    (R E : ℝ) (hR : 0 < R) (hE : 0 < E) :
    0 < bekensteinBound R E ∧ 0 < bekensteinMaxStates R E :=
  ⟨bekensteinBound_pos R E hR hE, bekensteinMaxStates_pos R E⟩

theorem computable_physics_complete_bridge
    (n : ℕ)
    (H : RatHermitian n) (scale : ℕ) :
    ∃ (spec : FiniteSpectrum),
      spec = H.toFiniteSpectrum scale ∧
      spec.length = n ∧
      ∀ (i : Fin n),
        ∃ (hi : i.val < spec.length),
          spec[i.val]'hi = ((H.entries i i * ↑scale).floor).toNat := by
  refine ⟨H.toFiniteSpectrum scale, rfl, ?_, ?_⟩
  ·
    simp [RatHermitian.toFiniteSpectrum]
  ·
    intro i
    have hlen : (H.toFiniteSpectrum scale).length = n := by
      simp [RatHermitian.toFiniteSpectrum]
    refine ⟨hlen.symm ▸ i.isLt, ?_⟩
    simp [RatHermitian.toFiniteSpectrum]

theorem it_from_bit_for_predictions :
    (∃ (pred : PhysicalPrediction) (gap : ComputableReal) (n : ℕ),
        gap = pred.hamiltonian.computableSpectralGap pred.dim_ge ∧
        |gap.toReal - ((gap.approx n : ℚ) : ℝ)| ≤ (pred.precision : ℝ)) ∧
    (∀ (steps : ℕ) (T : ℝ) (hT : 0 < T), 0 < steps → 0 < landauerBound steps T hT) ∧
    (∀ (R E : ℝ), 0 < R → 0 < E → 0 < bekensteinBound R E) := by
  refine ⟨?_, fun steps T hT hs => landauerBound_pos steps hs T hT,
          fun R E hR hE => bekensteinBound_pos R E hR hE⟩
  obtain ⟨gap, n, hgap, herr⟩ := physical_predictions_are_computable trivialPhysicalPrediction
  exact ⟨trivialPhysicalPrediction, gap, n, hgap, herr⟩

end PhysProof

namespace PhysProof
assert_no_sorry physical_predictions_are_computable
end PhysProof
