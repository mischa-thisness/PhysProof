import Mathlib.Util.AssertNoSorry
import OAI.InformationTheory.PhotonNumber.Inequality
import PhysProof.Util.AssertPureKernel

/-! Bosonic Entropy-Photon-Number Inequality Bridge — Exact beam-splitter EPNI for finite-energy n-mode bosonic states. -/

namespace PhysProof.Quantum.PhotonNumber

noncomputable section

open OAI.EntropyPhotonNumber

theorem entropy_photon_number_inequality
    (n : ℕ) (hn : 1 ≤ n) (ρA ρB ρC : State n)
    (hA : FiniteEnergy ρA) (hB : FiniteEnergy ρB)
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hC : IsBeamSplitterOutput η ρA ρB ρC) :
    η * gInv (entropy ρA / n) + (1 - η) * gInv (entropy ρB / n) ≤
      gInv (entropy ρC / n) :=
  OAI.EntropyPhotonNumber.entropy_photon_number_inequality n hn ρA ρB ρC hA hB η hη hC

theorem epni_entropy_closed {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    {ρ σ : State n} (hρ : FiniteEnergy ρ) (hσ : FiniteEnergy σ) :
    g (η * gInv (entropy ρ / n) + (1 - η) * gInv (entropy σ / n)) ≤
      entropy (beamOutput η hη ρ σ) / n :=
  OAI.EntropyPhotonNumber.epni_entropy_closed hn hη hρ hσ

assert_no_sorry entropy_photon_number_inequality
assert_pure_kernel entropy_photon_number_inequality
assert_no_sorry epni_entropy_closed
assert_pure_kernel epni_entropy_closed

end

end PhysProof.Quantum.PhotonNumber
