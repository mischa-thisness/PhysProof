import PhysProof.Physics.CondensedMatter.CrystalLattice
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Util.AssertNoSorry

/-! Bloch Theory — Bloch waves, band structure E_n(k), direct and indirect band gaps. -/

namespace PhysProof

structure BlochWave (d : ℕ) (L : BravaisLattice d) where
  crystalMomentum : EuclideanSpace ℝ (Fin d)
  periodicPart : EuclideanSpace ℝ (Fin d) → ℂ
  periodic : ∀ (r : EuclideanSpace ℝ (Fin d)) (n : LatticeSiteVec d),
    periodicPart (r + L.position n) = periodicPart r

structure BandStructure (d : ℕ) (L : BravaisLattice d) where
  energy : ℕ → EuclideanSpace ℝ (Fin d) → ℝ
  ordered : ∀ (n : ℕ) (k : EuclideanSpace ℝ (Fin d)),
    energy n k ≤ energy (n + 1) k

def hasDirectBandGap {d : ℕ} {L : BravaisLattice d}
    (bs : BandStructure d L) (n : ℕ)
    (k : EuclideanSpace ℝ (Fin d)) (Δ : ℝ) : Prop :=
  0 < Δ ∧ bs.energy (n + 1) k - bs.energy n k ≥ Δ

def hasIndirectBandGap {d : ℕ} {L : BravaisLattice d}
    (bs : BandStructure d L) (n : ℕ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ (k₁ k₂ : EuclideanSpace ℝ (Fin d)),
    bs.energy (n + 1) k₁ - bs.energy n k₂ ≥ Δ

end PhysProof

namespace PhysProof
assert_no_sorry hasIndirectBandGap
end PhysProof
