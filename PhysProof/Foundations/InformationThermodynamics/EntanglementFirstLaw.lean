import PhysProof.Targets.HolographicEntropy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! First Law of Entanglement in Finite Dimension — Along any curve of density matrices through a Gibbs state, the entropy changes at first order by β times the change of the energy, because relative entropy has its minimum there. -/

namespace PhysProof.EntanglementFirstLaw

open HolographicEntropy

theorem first_law_of_entanglement {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (H : HermitianMat d ℂ) (ρ : ℝ → MState d) {S' E' : ℝ}
    (h0 : ρ 0 = QuantumLandauerErasure.gibbsState β H)
    (hS : HasDerivAt (fun s => Sᵥₙ (ρ s)) S' 0)
    (hE : HasDerivAt (fun s => (ρ s).exp_val H) E' 0) : S' = β * E' := by
  have hmin : IsLocalMin (fun s => β * (ρ s).exp_val H - Sᵥₙ (ρ s)) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have h := (casini_bekenstein_from_relative_entropy β H (ρ s)).2.1
    simp only [h0]
    linarith
  have h := hmin.hasDerivAt_eq_zero ((hE.const_mul β).sub hS)
  linarith

end PhysProof.EntanglementFirstLaw

assert_no_sorry PhysProof.EntanglementFirstLaw.first_law_of_entanglement
assert_pure_kernel PhysProof.EntanglementFirstLaw.first_law_of_entanglement
